// Check the four graphs in the proof about two active disjoint stars.
// Compile with a C++20 compiler and run without arguments.
// Each 16-bit mask encodes edges in a four-by-four bipartite graph.
// In a two-by-two array of such masks, cell (0,0) is A, cell (0,1) is B,
// cell (1,0) is C, and cell (1,1) is D.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = unsigned;
constexpr int limit = 1 << 16;
constexpr std::array<Mask, 8> lines{15,   240,  3840,  61440,
                                    4369, 8738, 17476, 34952};
std::array<Mask, limit> core{}, rank_z{};
std::vector<Mask> graphs, first;

Mask prune(Mask x) {
  for (;;) {
    Mask before = x;
    for (auto line : lines)
      if (std::has_single_bit(line & x))
        x &= ~line;
    if (x == before)
      return x;
  }
}

// Cycle dimension = edges - incident vertices + nontrivial components.
unsigned cycles(Mask x) {
  int answer = std::popcount(x);
  for (auto line : lines)
    answer -= (x & line) != 0;
  while (x != 0) {
    ++answer;
    Mask component = x & -x;
    for (;;) {
      Mask before = component;
      for (auto line : lines)
        if (line & component)
          component |= line & x;
      if (component == before)
        break;
    }
    x &= ~component;
  }
  return answer;
}

void prepare() {
  std::array<bool, limit> seen{};
  for (Mask x = 1; x < limit; ++x) {
    core[x] = prune(x);
    if (core[x] != x)
      continue;
    rank_z[x] = cycles(x);
    graphs.push_back(x);
    if (rank_z[x] > 2 || seen[x])
      continue;
    first.push_back(x);
    std::array<unsigned, 4> p{0, 1, 2, 3}, q = p;
    do {
      do {
        Mask v = 0;
        for (int i = 0; i < 4; i++)
          for (int j = 0; j < 4; j++)
            if (x & (1u << (4 * i + j)))
              v |= 1u << (4 * p[i] + q[j]);
        seen[v] = true;
      } while (std::next_permutation(q.begin(), q.end()));
    } while (std::next_permutation(p.begin(), p.end()));
  }
}

// A three-position witness on one disjoint input and both tags.
// First require a copy in another layer, then prune the two tag directions.
bool witness(Mask x, Mask y, Mask z) {
  while ((x & y) | (x & z) | (y & z)) {
    Mask a = core[x & (y | z)], b = core[y & (x | z)], c = core[z & (x | y)];
    if (a == x && b == y && c == z)
      return true;
    x = a;
    y = b;
    z = c;
  }
  return false;
}

// A three-position witness on both disjoint inputs and one tag.
// Number the eight used cells of the three-by-three array in row-major order.
// Deleting the other tag takes a union over that label at each cell.
bool other_witness(Mask a, Mask b, Mask c, Mask d, int tag) {
  const std::array<Mask, 8> cells{a, b, a ^ b, c, d, c ^ d, a ^ c, b ^ d};
  bool present[4][3][3]{};
  for (int q = 0; q < 4; q++)
    for (int k = 0; k < 8; k++)
      present[q][k / 3][k % 3] = (lines[4 * tag + q] & cells[k]) != 0;
  bool changed;
  do {
    changed = false;
    for (int q = 0; q < 4; q++)
      for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
          if (!present[q][i][j])
            continue;
          bool vertical = false, horizontal = false, copy = false;
          for (int z = 0; z < 3; z++) {
            if (z != i && present[q][z][j])
              vertical = true;
            if (z != j && present[q][i][z])
              horizontal = true;
          }
          for (int z = 0; z < 4; z++)
            if (z != q && present[z][i][j])
              copy = true;
          if (!vertical || !horizontal || !copy) {
            present[q][i][j] = false;
            changed = true;
          }
        }
  } while (changed);
  for (auto &plane : present)
    for (auto &row : plane)
      for (bool value : row)
        if (value)
          return true;
  return false;
}

int main() {
  prepare();
  // In a projection with both tags, the first two layers of any
  // adjacent pair also force their symmetric difference at the star.
  std::array<std::vector<std::uint16_t>, limit> neighbors;
  for (Mask x : graphs) {
    if (rank_z[x] > 6)
      continue;
    for (Mask y : graphs) {
      if (rank_z[x] + rank_z[y] > 7)
        continue; // two further nonempty graphs
      if (!witness(x, y, x ^ y))
        neighbors[x].push_back(y);
    }
  }
  std::uint64_t triples = 0, arrays = 0, survivors = 0;
  for (Mask a : first) {
    unsigned low = rank_z[a];
    for (Mask b : neighbors[a]) {
      if (rank_z[b] < low)
        continue;
      for (Mask c : neighbors[a]) {
        // Equality would already give a three-position witness.
        if (b >= c || rank_z[c] < low || 2 * low + rank_z[b] + rank_z[c] > 9)
          continue;
        if (witness(a | b, c, a ^ c) || witness(a | c, b, a ^ b))
          continue;
        ++triples;
        for (Mask d : neighbors[b]) {
          if (rank_z[d] < low || low + rank_z[b] + rank_z[c] + rank_z[d] > 9)
            continue;
          if (witness(a | b, c | d, (a ^ c) | (b ^ d)))
            continue;
          if (witness(a | c, b | d, (a ^ b) | (c ^ d)))
            continue;
          ++arrays;
          if (other_witness(a, b, c, d, 0) || other_witness(a, b, c, d, 1))
            continue;
          std::cerr << "unresolved " << a << " " << b << " " << c << " " << d
                    << "\n";
          ++survivors;
        }
      }
    }
  }
  std::cout << "graphs " << graphs.size() << " first choices " << first.size()
            << " triples " << triples << " arrays " << arrays << " survivors "
            << survivors << "\n";
  return (graphs.size() != 9719 || first.size() != 14 || !triples || !arrays ||
          survivors != 0);
}
