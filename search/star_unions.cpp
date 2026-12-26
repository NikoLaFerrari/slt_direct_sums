// An independent check of the four-graph lemma.  This enumeration starts
// with unions of graphs, then tries every subgraph compatible with the
// surviving unions.  It uses only peeling and permutations of labels.
// Build with c++ -std=c++20 -O3 star_unions.cpp -o /tmp/star_unions
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = std::uint32_t;
using Pair = std::array<Mask, 2>;
constexpr Mask limit = 1 << 16;
std::array<Mask, limit> kernel{};
std::array<Mask, 4> row{}, column{};
std::vector<Mask> graphs, unions;

void init() {
  std::array<bool, limit> seen{};
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 4; j++) {
      row[i] |= 1u << (4 * i + j);
      column[j] |= 1u << (4 * i + j);
    }
  for (Mask z = 1; z < limit; z++) {
    Mask drop = 0;
    for (int a = 0; a < 4; a++) {
      if (std::popcount(z & row[a]) == 1)
        drop |= z & row[a];
      if (std::popcount(z & column[a]) == 1)
        drop |= z & column[a];
    }
    if (drop) {
      kernel[z] = kernel[z ^ drop];
      continue;
    }
    kernel[z] = z;
    graphs.push_back(z);
    if (seen[z])
      continue;
    unions.push_back(z);
    std::array<int, 4> p{0, 1, 2, 3}, q = p;
    do {
      do {
        Mask r = 0;
        for (int a = 0; a < 4; a++)
          for (int b = 0; b < 4; b++)
            if (z & (1u << (4 * a + b)))
              r |= 1u << (4 * p[a] + q[b]);
        seen[r] = true;
      } while (std::next_permutation(q.begin(), q.end()));
    } while (std::next_permutation(p.begin(), p.end()));
  }
}

// True if the three layers on the two tags peel completely.
bool clear(Mask a, Mask b, Mask c) {
  while (a | b | c) {
    Mask x = kernel[a & (b | c)], y = kernel[b & (a | c)],
         z = kernel[c & (a | b)];
    if (x == a && y == b && z == c)
      return false;
    a = x;
    b = y;
    c = z;
  }
  return true;
}

// Direct peeling with both disjoint positions and just one tag.
// Words are encoded by 12*i + 4*j + q, with 2 for the star.
bool cube(Mask a, Mask b, Mask c, Mask d, const std::array<Mask, 4> &lines) {
  const Mask cells[]{a, b, a ^ b, c, d, c ^ d, a ^ c, b ^ d};
  std::vector<int> words;
  for (int k = 0; k < 8; k++)
    for (int q = 0; q < 4; q++)
      if (cells[k] & lines[q])
        words.push_back(4 * k + q);
  while (!words.empty()) {
    std::vector<int> keep;
    for (int x : words) {
      bool first = false, second = false, tag = false;
      for (int y : words)
        if (x != y) {
          first |= x % 12 == y % 12;
          second |= x / 12 == y / 12 && x % 4 == y % 4;
          tag |= x / 4 == y / 4;
        }
      if (first && second && tag)
        keep.push_back(x);
    }
    if (keep.size() == words.size())
      return true;
    words.swap(keep);
  }
  return false;
}

std::vector<Mask> inside(Mask big) {
  std::vector<Mask> out;
  for (auto x : graphs)
    if ((x | big) == big)
      out.push_back(x);
  return out;
}

int main() {
  init();
  long long pairs = 0, viable = 0, promising = 0, arrays = 0, survivors = 0;
  for (Mask z : unions) {
    auto sub = inside(z);
    std::vector<Pair> choices;
    for (auto x : sub)
      for (auto y : sub)
        if (x < y && (x | y) == z && clear(x, y, x ^ y))
          choices.push_back({x, y});
    pairs += choices.size();

    // (a,b) are the two row unions, (c,d) the two column unions.
    for (auto [a, b] : choices)
      for (auto [c, d] : choices) {
        if (Pair{a, b} > Pair{c, d})
          continue; // transpose
        Mask p = kernel[a & c], q = kernel[a & d], r = kernel[b & c],
             s = kernel[b & d];
        if (!p || !q || !r || !s || (p | q) != a || (r | s) != b ||
            (p | r) != c || (q | s) != d)
          continue;
        ++viable;
        // These star layers are forced even if p,q,r,s are made smaller.
        // A shared tag pair can avoid a row-star occurrence only if the
        // two rows agree on its columns, which the column unions prescribe.
        if (!clear(a, b, (p ^ r) | (q ^ s)) || !clear(c, d, (p ^ q) | (r ^ s)))
          continue;
        ++promising;
        auto P = inside(p), Q = inside(q), R = inside(r), S = inside(s);
        for (auto x : P)
          for (auto y : Q)
            for (auto u : R)
              for (auto v : S) {
                if ((x | y) != a || (u | v) != b || (x | u) != c ||
                    (y | v) != d)
                  continue;
                ++arrays;
                if (!cube(x, y, u, v, row) && !cube(x, y, u, v, column)) {
                  std::cerr << "unresolved " << x << " " << y << " " << u << " "
                            << v << "\n";
                  ++survivors;
                }
              }
      }
  }
  std::cout << "unions " << unions.size() << " pairs " << pairs << " viable "
            << viable << " promising " << promising << " arrays " << arrays
            << " survivors " << survivors << "\n";
  return unions.size() != 67 || pairs != 40704 || viable != 696149 ||
         promising != 104 || arrays != 484 || survivors != 0;
}
