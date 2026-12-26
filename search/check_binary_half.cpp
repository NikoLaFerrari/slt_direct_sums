// Independent exhaustive test for a binary half of TTTB, directly on all 2^27 supports.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>

using Mask = std::uint32_t;
constexpr int count = 27;
constexpr Mask bit(int i) { return Mask(1) << i; }

int main() {
    std::array<std::array<int, 3>, count> word{};
    std::array<std::array<Mask, 3>, count> adjacent{};
    for (int h = 0; h < count; ++h)
        word[h] = {h / 9, (h / 3) % 3, h % 3};
    for (int h = 0; h < count; ++h)
        for (int k = 0; k < count; ++k)
            for (int j = 0; j < 3; ++j)
                if (word[h][j] != word[k][j] && word[h][(j + 1) % 3] == word[k][(j + 1) % 3] &&
                    word[h][(j + 2) % 3] == word[k][(j + 2) % 3])
                    adjacent[h][j] |= bit(k);
    std::array<bool, 512> forest{};
    for (int m = 0; m < 512; ++m) {
        int graph = m;
        while (graph) {
            int remove = 0;
            for (int e = 0; e < 9; ++e)
                if (graph & (1 << e)) {
                    if (std::popcount(unsigned(graph & (7 << (3 * (e / 3))))) < 2 ||
                        std::popcount(unsigned(graph & (73 << (e % 3)))) < 2)
                        remove |= 1 << e;
                }
            if (!remove)
                break;
            graph &= ~remove;
        }
        forest[m] = graph == 0;
    }
    std::array<unsigned long long, 4> passed{};
    for (Mask hset = 1; hset < bit(count); ++hset) {
        if (std::popcount(hset) > 16)
            continue;
        ++passed[0];
        Mask deficient = 0;
        std::array<Mask, count> immediate{};
        bool ok = true;
        for (Mask s = hset; s; s &= s - 1) {
            int h = std::countr_zero(s), degree = 0;
            for (int j = 0; j < 3; ++j) {
                if (adjacent[h][j] & hset)
                    ++degree;
                else if (word[h][j] != 2)
                    ok = false;
            }
            if (!ok || degree < 2) {
                ok = false;
                break;
            }
            if (degree == 2)
                deficient |= bit(h);
            for (int j = 0; j < 3; ++j) {
                Mask others = adjacent[h][j] & hset;
                if ((degree == 2 || word[h][j] != 2) && std::has_single_bit(others))
                    immediate[h] |= others;
            }
        }
        if (!ok)
            continue;
        ++passed[1];
        if (std::popcount(deficient) > 4)
            continue;
        ++passed[2];
        for (Mask s = hset; s && ok; s &= s - 1) {
            int h = std::countr_zero(s);
            Mask todo = bit(h), seen = 0;
            while (todo) {
                int k = std::countr_zero(todo);
                seen |= bit(k);
                todo = (todo | immediate[k]) & ~seen;
            }
            for (int j = 0; j < 3; ++j) {
                int m = 0;
                for (Mask v = seen; v; v &= v - 1) {
                    auto w = word[std::countr_zero(v)];
                    m |= 1 << (3 * w[j] + w[(j + 1) % 3]);
                }
                if (!forest[m])
                    ok = false;
            }
        }
        if (!ok)
            continue;
        ++passed[3];
    }
    for (auto count : passed)
        std::cout << count << ' ';
    std::cout << '\n';
    return passed == std::array<unsigned long long, 4>{117588918, 54868, 17905, 0} ? 0 : 1;
}
