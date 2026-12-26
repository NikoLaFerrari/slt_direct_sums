#pragma once
// Five-bit support, degree, projection and symmetry operations.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <unordered_set>
#include <vector>

using Mask = std::uint32_t;
using namespace std;

constexpr Mask bit(int i) { return Mask{1} << i; }

struct Projection {
  vector<Mask> cells;
  bool full(Mask s) const {
    for (auto cell : cells)
      if (!(s & cell))
        return false;
    return true;
  }
};

struct Cube {
  array<Mask, 32> adjacent{};
  array<Mask, 5> zeros{};
  array<vector<Projection>, 6> tests;
  vector<array<int, 32>> moves;

  Cube() {
    for (int w = 0; w < 32; ++w) {
      for (int j = 0; j < 5; ++j) {
        adjacent[w] |= bit(w ^ (1 << j));
        if (!(w & (1 << j)))
          zeros[j] |= bit(w);
      }
    }
    for (unsigned group = 1; group < 32; ++group) {
      Projection proj;
      for (unsigned y = 0; y < 32; ++y) {
        if (y & ~group)
          continue;
        Mask m = 0;
        for (unsigned w = 0; w < 32; ++w)
          if ((w & group) == y)
            m |= bit(w);
        proj.cells.push_back(m);
      }
      tests[popcount(group)].push_back(proj);
    }
    array<int, 5> p = {0, 1, 2, 3, 4};
    do {
      for (int translation = 0; translation < 32; ++translation) {
        array<int, 32> table{};
        for (int w = 0; w < 32; ++w) {
          table[w] = translation;
          for (int j = 0; j < 5; ++j)
            if (w & (1 << j))
              table[w] ^= 1 << p[j];
        }
        moves.push_back(table);
      }
    } while (next_permutation(p.begin(), p.end()));
  }

  Mask shattered(Mask s, int k) const {
    Mask flags = 0;
    int j = 0;
    for (const auto &test : tests[k]) {
      if (test.full(s))
        flags |= bit(j);
      ++j;
    }
    return flags;
  }

  // A bit-parallel degree threshold. Each pass processes one neighbor
  // direction, marking words which now have one, two or three neighbors.
  Mask degree(Mask s, int k) const {
    Mask one = 0, two = 0, three = 0;
    for (int j = 0; j < 5; ++j) {
      Mask n = ((s & zeros[j]) << (1 << j)) | ((s & ~zeros[j]) >> (1 << j));
      three |= two & n;
      two |= one & n;
      one |= n;
    }
    return s & (k == 1 ? one : k == 2 ? two : three);
  }

  // Words private to this first-tag value cannot move on that tag.
  // The remaining two tags allow at most two moves. Peel the set after
  // excluding one binary pattern and keep the greatest feasible subset.
  Mask peel(Mask s, Mask shared) const {
    for (;;) {
      Mask next = degree(s, 2) & (shared | degree(s, 3));
      if (next == s)
        return s;
      s = next;
    }
  }

  bool possible(Mask s, Mask shared) const {
    if (peel(s, shared) != s)
      return false;
    Mask need[4] = {};
    for (Mask t = s; t; t &= t - 1) {
      int v = countr_zero(t);
      int supply = popcount(adjacent[v] & s) + int((shared >> v) & 1);
      // Supply at most three requires moves on both remaining tags.
      // Supply at most four requires at least one of the two.
      if (supply <= 3)
        need[2] |= bit(v);
      if (supply <= 4)
        need[3] |= bit(v);
    }
    for (int k : {2, 3}) {
      if (!need[k])
        continue;
      for (const auto &test : tests[k]) {
        Mask missing = need[k];
        for (Mask cell : test.cells) {
          missing &= ~peel(s & ~cell, shared);
          if (!missing)
            break;
        }
        if (missing)
          return false;
      }
    }
    return true;
  }

  vector<Mask> orbit(Mask u) const {
    vector<Mask> ans;
    for (const auto &table : moves) {
      Mask v = 0;
      for (Mask t = u; t; t &= t - 1)
        v |= bit(table[countr_zero(t)]);
      ans.push_back(v);
    }
    sort(ans.begin(), ans.end());
    ans.erase(unique(ans.begin(), ans.end()), ans.end());
    return ans;
  }

  template <int MaxTriples = 4>
  array<set<Mask>, MaxTriples + 1> enumerate() const {
    // Translate any vertex and two of its neighbors to words 0,1,2.
    // Split on the last bit. Each word needs one neighbor within its
    // own half, and needs its twin in the other half if it has only one.
    vector<pair<Mask, Mask>> halves;
    for (Mask a = 0; a < (1u << 16); ++a)
      if (degree(a, 1) == a)
        halves.emplace_back(a, a ^ degree(a, 2));
    array<set<Mask>, MaxTriples + 1> output;
    unordered_set<Mask> visited;
    for (auto [a, x] : halves) {
      if ((a & 7) != 7)
        continue;
      for (auto [b, y] : halves) {
        if ((x & ~b) || (y & ~a))
          continue;
        Mask s = a | (b << 16);
        int t = popcount(shattered(s, 3));
        if (t > MaxTriples || shattered(s, 4))
          continue;
        if (visited.contains(s))
          continue;
        auto images = orbit(s);
        for (auto z : images)
          if ((z & 7) == 7)
            visited.insert(z);
        if (possible(s, s))
          output[t].insert(images.front());
      }
    }
    return output;
  }

  // If every first-tag value costs at least three triples, there are
  // exactly three values, at least two of which cost exactly three.
  // The SAT list below leaves just the shape 16383 at cost three.
  void check_last(const array<set<Mask>, 5> &shapes) const {
    constexpr Mask x = 16383;
    assert(shapes[3].contains(x));
    Mask tx = shattered(x, 3);
    auto candidates = orbit(x);
    vector<vector<Mask>> by_triples(1024);
    for (Mask rep : shapes[4]) {
      for (Mask z : orbit(rep))
        by_triples[shattered(z, 3)].push_back(z);
    }
    for (auto z : candidates)
      by_triples[shattered(z, 3)].push_back(z);
    long long pairs = 0, triples = 0, pass = 0;
    for (Mask y : candidates) {
      Mask ty = shattered(y, 3);
      if ((tx & ty) || shattered(x | y, 4))
        continue;
      ++pairs;
      for (int pattern = 0; pattern < 1024; ++pattern) {
        if (pattern & (tx | ty))
          continue;
        for (Mask z : by_triples[pattern]) {
          ++triples;
          Mask u = x | y | z;
          if (shattered(u, 4) || degree(u, 3) != u)
            continue;
          if (possible(x, y | z) && possible(y, x | z) && possible(z, x | y))
            ++pass;
        }
      }
    }
    cerr << "Last case: " << pairs << " pairs, " << triples << " triples, "
         << pass << " survivors\n";
    assert(pairs == 76 && triples == 2421824 && pass == 0);
  }
};

