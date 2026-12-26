// Exhaustive residual-support checks for the TTTB, TTTT and TBBBB marginal shapes.
// Build with c++ -std=c++20 -O3 check_residual_supports.cpp -o check_supports.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = std::uint32_t;
using Wide = unsigned __int128; // GCC and Clang, up to 81 ternary words
constexpr Mask one(int i) { return Mask{1} << i; }
constexpr Wide wide_one(int i) { return Wide{1} << i; }
int first(Wide s) {
    auto lo = static_cast<std::uint64_t>(s);
    return lo ? std::countr_zero(lo) : 64 + std::countr_zero(static_cast<std::uint64_t>(s >> 64));
}

std::array<bool, 512> forest_table() {
    std::array<bool, 512> forest{};
    for (int graph = 0; graph < 512; ++graph) {
        int component[6] = {0, 1, 2, 3, 4, 5};
        forest[graph] = true;
        for (int e = 0; e < 9; ++e)
            if (graph & (1 << e)) {
                int a = component[e / 3], b = component[3 + e % 3];
                if (a == b) {
                    forest[graph] = false;
                    break;
                }
                for (int &v : component)
                    if (v == b)
                        v = a;
            }
    }
    return forest;
}

class Cube {
    int dimensions_;
    std::vector<int> sizes_;
    std::array<std::array<int, 5>, 81> label_{};
    std::array<std::array<Wide, 5>, 81> neighbors_{};
    std::array<bool, 512> forest_ = forest_table();

  public:
    explicit Cube(int d) : Cube(std::vector<int>(d, 3)) {}
    explicit Cube(std::vector<int> sizes) : dimensions_(sizes.size()), sizes_(sizes) {
        int size = 1;
        for (int n : sizes)
            size *= n;
        for (int i = 0; i < size; ++i) {
            for (int j = 0, stride = 1; j < dimensions_; stride *= sizes[j], ++j) {
                int a = (i / stride) % sizes[j];
                label_[i][j] = a;
                for (int b = 0; b < sizes[j]; ++b)
                    if (a != b)
                        neighbors_[i][j] |= wide_one(i + (b - a) * stride);
            }
        }
    }

    // Delete a projected pair fiber, then peel all contexts where a fixed
    // pure word could no longer have its required residual moves.
    bool forced_pair_cycle(Wide support, int minimum) const {
        for (int j = 0; j < dimensions_; ++j)
            for (int k = j + 1; k < dimensions_; ++k) {
                std::array<int, 81> forced{};
                for (int a = 0; a < sizes_[j]; ++a)
                    for (int b = 0; b < sizes_[k]; ++b) {
                        Wide state = support;
                        for (Wide t = support; t; t &= t - 1) {
                            int h = first(t);
                            if (label_[h][j] == a && label_[h][k] == b)
                                state &= ~wide_one(h);
                        }
                        Wide previous;
                        do {
                            previous = state;
                            for (Wide t = state; t; t &= t - 1) {
                                int h = first(t), moves = 0;
                                bool valid = true;
                                for (int d = 0; d < dimensions_; ++d) {
                                    if (neighbors_[h][d] & state)
                                        ++moves;
                                    else if (sizes_[d] == 3 && label_[h][d] < 2)
                                        valid = false;
                                }
                                if (!valid || moves < minimum)
                                    state &= ~wide_one(h);
                            }
                        } while (state != previous);
                        for (Wide t = support & ~state; t; t &= t - 1)
                            forced[first(t)] |= 1 << (3 * a + b);
                    }
                for (Wide t = support; t; t &= t - 1)
                    if (!forest_[forced[first(t)]])
                        return true;
            }
        return false;
    }

    // Every nonempty pure layer is a pseudocube on the two distinguished axes.
    // If a move is mandatory and has just one possible destination, the layer
    // is included there. All contexts reachable from the same start consequently
    // carry a common cycle. Each pair projection of those contexts must be a forest.
    bool admissible(Wide support, Wide &boundary, bool binary_cut = false, int minimum = -1) const {
        if (minimum < 0)
            minimum = dimensions_ - 1;
        std::array<Wide, 81> implies{};
        boundary = 0;
        for (Wide s = support; s; s &= s - 1) {
            int i = first(s), active = 0;
            for (int j = 0; j < dimensions_; ++j) {
                if (neighbors_[i][j] & support)
                    ++active;
                else if (sizes_[j] == 3 && label_[i][j] < 2)
                    return false;
            }
            if (active < minimum)
                return false;
            bool deficient = active == minimum;
            if (deficient)
                boundary |= wide_one(i);
            for (int j = 0; j < dimensions_; ++j) {
                Wide choices = neighbors_[i][j] & support;
                if ((deficient || (sizes_[j] == 3 && label_[i][j] < 2)) && choices &&
                    !(choices & (choices - 1)))
                    implies[i] |= choices;
            }
        }
        if (binary_cut && std::popcount(static_cast<Mask>(boundary)) > 4)
            return false;
        for (Wide s = support; s; s &= s - 1) {
            Wide pending = wide_one(first(s)), reached = 0;
            while (pending) {
                int i = first(pending);
                reached |= wide_one(i);
                pending = (pending | implies[i]) & ~reached;
            }
            for (int i = 0; i < dimensions_; ++i)
                for (int j = i + 1; j < dimensions_; ++j) {
                    int graph = 0;
                    for (Wide t = reached; t; t &= t - 1) {
                        int h = first(t);
                        graph |= 1 << (3 * label_[h][i] + label_[h][j]);
                    }
                    if (!forest_[graph])
                        return false;
                }
        }
        return true;
    }
};

struct Slice {
    Mask support;
    int size;
    Mask boundary;
    // For each axis j and value a, the nine-bit section at h_j=a.
    std::array<std::array<Mask, 3>, 3> section{};
};

std::vector<Slice> make_slices() {
    // All noncentral singletons in any single-coordinate line are impossible.
    // First enumerate the planes that respect this rule along their two axes.
    std::vector<Mask> planes;
    for (Mask m = 0; m < 512; ++m) {
        bool valid = true;
        for (int a = 0; a < 3; ++a) {
            Mask row = (m >> (3 * a)) & 7, col = (m >> a) & 73;
            if (row == 1 || row == 2 || col == 1 || col == 8)
                valid = false;
        }
        if (valid)
            planes.push_back(m);
    }
    Cube triple(3);
    std::vector<Slice> slices;
    for (Mask a : planes)
        for (Mask b : planes)
            for (Mask c : planes) {
                if ((a ^ b) & ~c)
                    continue;
                Mask support = a | (b << 9) | (c << 18);
                Wide boundary = 0;
                if (!support || !triple.admissible(support, boundary))
                    continue;
                Slice slice{support, std::popcount(support), static_cast<Mask>(boundary)};
                for (Mask t = support; t; t &= t - 1) {
                    int h = std::countr_zero(t);
                    std::array<int, 3> word{h % 3, h / 3 % 3, h / 9};
                    for (int j = 0; j < 3; ++j)
                        slice.section[j][word[j]] |= one(word[(j + 1) % 3] + 3 * word[(j + 2) % 3]);
                }
                slices.push_back(slice);
            }
    return slices;
}

bool line_counts(Mask a, Mask b, Mask c, int total) {
    // An exceptional line has three occupied slices, costs four in place
    // of three and contributes four independent pure cycles to the projection.
    if ((a ^ b) & ~c)
        return false;
    int exceptional = std::max(0, std::popcount(a | b) - 8);
    return std::popcount(a & b & c) >= exceptional && total + exceptional <= 36 &&
           std::popcount(a | b | c) + 3 * exceptional <= 28;
}

std::uint64_t check_four_binary_one_ternary() {
    Cube half({2, 2, 2, 2}), whole({2, 2, 2, 2, 3});
    std::vector<Slice> layers;
    Wide boundary;
    for (Mask mask = 1; mask < (1u << 16); ++mask)
        if (half.admissible(mask, boundary, false, 2))
            layers.push_back({mask, std::popcount(mask), static_cast<Mask>(boundary)});
    std::array<std::uint64_t, 3> counts{};
    for (const auto &a : layers)
        for (const auto &b : layers) {
            if (a.support > b.support)
                continue; // the two private labels are interchangeable
            int p = std::popcount(a.support | b.support);
            if (p > 11)
                continue;
            int exceptional = std::max(0, p - 8);
            for (const auto &c : layers) {
                if ((a.support ^ b.support) & ~c.support)
                    continue;
                if (a.size + b.size + c.size + exceptional > 28)
                    continue;
                if (std::popcount(a.support | b.support | c.support) + 3 * exceptional > 20)
                    continue;
                if (c.boundary & ~(a.support | b.support))
                    continue;
                if (std::popcount(a.support & b.support & c.support & ~c.boundary) < exceptional)
                    continue;
                Mask used = a.support | b.support | c.support;
                bool varies = true;
                for (int j = 0; j < 4; ++j) {
                    int labels = 0;
                    for (Mask t = used; t; t &= t - 1)
                        labels |= 1 << ((std::countr_zero(t) >> j) & 1);
                    if (labels != 3)
                        varies = false;
                }
                if (!varies)
                    continue;
                ++counts[0];
                Wide h = Wide(a.support) | (Wide(b.support) << 16) | (Wide(c.support) << 32);
                if (!whole.admissible(h, boundary, false, 3))
                    continue;
                ++counts[1];
                if (!whole.forced_pair_cycle(h, 3))
                    ++counts[2];
            }
        }
    std::cout << "TBBBB supports after line, reachability, and pair-deletion tests: " << counts[0] << " "
              << counts[1] << " " << counts[2] << "\n";
    return counts[0] != 140904 || counts[1] != 2704 || counts[2] != 0;
}

int main() {
    auto slices = make_slices();
    int binary_survivors = 0;
    for (const auto &s : slices)
        if (s.size <= 16 && std::popcount(s.boundary) <= 4)
            ++binary_survivors;
    std::cout << "Admissible three-axis supports: " << slices.size()
              << "\nTTTB low-cost binary halves: " << binary_survivors << std::endl;

    // Index the possible central slice by blocks of nine required bits. Each
    // pair of private slices needs their symmetric difference in the center.
    std::array<std::array<std::vector<int>, 512>, 3> covering;
    for (int i = 0; i < static_cast<int>(slices.size()); ++i) {
        for (int k = 0; k < 3; ++k) {
            Mask block = (slices[i].support >> (9 * k)) & 511;
            for (Mask sub = block;; sub = (sub - 1) & block) {
                covering[k][sub].push_back(i);
                if (!sub)
                    break;
            }
        }
    }
    Cube quadruple(4);
    std::uint64_t counts[3]{};
    for (const auto &a : slices) {
        if (a.size > 13)
            continue;
        for (const auto &b : slices) {
            if (b.size > 13 || std::popcount(a.support | b.support) > 13)
                continue;
            Mask need = a.support ^ b.support;
            const std::vector<int> *options = &covering[0][need & 511];
            for (int k = 1; k < 3; ++k) {
                const auto &v = covering[k][(need >> (9 * k)) & 511];
                if (v.size() < options->size())
                    options = &v;
            }
            for (int index : *options) {
                const auto &c = slices[index];
                int total = a.size + b.size + c.size;
                if (!line_counts(a.support, b.support, c.support, total))
                    continue;
                if (c.boundary & ~(a.support | b.support))
                    continue;
                std::array<std::array<Mask, 3>, 4> sections{};
                sections[3] = {a.support, b.support, c.support};
                bool valid = true;
                for (int j = 0; j < 3 && valid; ++j) {
                    auto &plane = sections[j];
                    for (int v = 0; v < 3; ++v)
                        plane[v] = a.section[j][v] | (b.section[j][v] << 9) | (c.section[j][v] << 18);
                    valid = line_counts(plane[0], plane[1], plane[2], total);
                }
                if (!valid)
                    continue;
                ++counts[0];
                Wide support = Wide(a.support) | (Wide(b.support) << 27) | (Wide(c.support) << 54);
                Wide boundary = 0;
                if (!quadruple.admissible(support, boundary))
                    continue;
                ++counts[1];
                for (int j = 0; j < 4 && valid; ++j) {
                    const auto &plane = sections[j];
                    // An exceptional line needs a central-only pure edge.
                    // There must be a move on every other residual axis there.
                    int eligible = 0;
                    Mask common = plane[0] & plane[1] & plane[2];
                    for (Mask t = common; t; t &= t - 1) {
                        int k = std::countr_zero(t), h;
                        if (j == 3)
                            h = 54 + k;
                        else {
                            std::array<int, 4> w{};
                            w[j] = 2;
                            w[(j + 1) % 3] = k % 3;
                            w[(j + 2) % 3] = k / 3 % 3;
                            w[3] = k / 9;
                            h = w[0] + 3 * w[1] + 9 * w[2] + 27 * w[3];
                        }
                        if (!(boundary & wide_one(h)))
                            ++eligible;
                    }
                    valid = std::popcount(plane[0] | plane[1]) - eligible <= 8;
                }
                if (valid)
                    ++counts[2];
            }
        }
    }
    std::cout << "TTTT supports after line, reachability, and central-label tests: " << counts[0] << " "
              << counts[1] << " " << counts[2] << "\n";
    auto five = check_four_binary_one_ternary();
    return slices.size() == 27720 && binary_survivors == 0 && counts[0] == 642677 && counts[1] == 19097 &&
                   counts[2] == 0 && !five
               ? 0
               : 1;
}
