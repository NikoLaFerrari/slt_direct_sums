// Verify the local inequality with one ternary position and two bits.
// Compile with a C++20 compiler and -O3. All calculations are integral.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error "Verification requires assertions"
#endif
using namespace std;
using Mask = unsigned;
constexpr int words = 12, sizeU = 1 << words;
constexpr Mask bit(int i) { return 1u << i; }
int slice(Mask u, int a) { return (u >> (4 * a)) & 15; }
int bits(Mask u) { return slice(u, 0) | slice(u, 1) | slice(u, 2); }
int degree(Mask u, int w) {
  return bool(u & bit(w ^ 1)) + bool(u & bit(w ^ 2)) +
         bool((u ^ bit(w)) & (0x111u << (w % 4)));
}
// Canonicalization uses all permutations of the ternary alphabet
// and all isometries of the square.
Mask canonical(Mask u) {
  Mask best = u;
  array<int, 3> perm = {0, 1, 2};
  do {
    for (int f = 0; f < 4; f++)
      for (int sw = 0; sw < 2; sw++) {
        Mask r = 0;
        for (int w = 0; w < words; w++)
          if (u & bit(w)) {
            int j = (w % 4) ^ f;
            if (sw)
              j = (j >> 1) | ((j & 1) << 1);
            r |= bit(4 * perm[w / 4] + j);
          }
        best = min(best, r);
      }
  } while (next_permutation(perm.begin(), perm.end()));
  return best;
}
struct Info {
  // pair records the pure square and the six rectangles on a bit and
  // two ternary levels. full lists levels with all four bit patterns.
  Mask u = 0, low = 0, pair = 0, full = 0;
  array<Mask, 2> varying{};
  int cost = 0, triples = 0;
};
Info info[sizeU];
vector<Mask> layers;
void initialize() {
  for (Mask u = 1; u < sizeU; u++) {
    auto &t = info[u];
    t.u = u;
    bool good = true;
    for (int v = 0; v < words; v++)
      if (u & bit(v)) {
        int d = degree(u, v);
        if (d < 2)
          good = false;
        if (d == 2)
          t.low |= bit(v);
      }
    if (!good)
      continue;
    if (bits(u) == 15)
      t.cost++, t.pair = 1;
    for (int a = 0; a < 3; a++)
      if (slice(u, a) == 15)
        t.full |= bit(a);
    t.triples = max(0, popcount(t.full) - 1);
    for (int i = 0; i < 2; i++) {
      int pattern = i ? 3 : 5;
      for (int a = 0; a < 3; a++) {
        int s = slice(u, a);
        if ((s & pattern) && (s & (15 ^ pattern)))
          t.varying[i] |= bit(a);
      }
      t.cost += max(0, popcount(t.varying[i]) - 1);
      for (int a = 0; a < 3; a++)
        if ((t.varying[i] | bit(a)) == 7)
          t.pair |= bit(1 + 3 * i + a);
    }
    assert(t.cost > 0);
    layers.push_back(u);
  }
}
// At each word of U the cells carrying it must supply at least four
// units in total. A word of layer degree two supplies one, of degree
// three supplies two. The prices below have denominator eight.
using Prices = array<int, words>;
Prices prices(Mask u) {
  switch (u) {
  case 255:
    return {0, 4, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0};
  case 1023:
    return {0, 2, 2, 0, 2, 0, 0, 6, 6, 0, 0, 0};
  case 1983:
    return {0, 0, 0, 0, 8, 0, 0, 8, 0, 0, 8, 0};
  case 2031:
    return {0, 0, 0, 4, 0, 4, 4, 0, 0, 8, 8, 0};
  case 2047:
    return {2, 0, 0, 6, 0, 2, 2, 0, 0, 6, 6, 0};
  case 4095:
    return {4, 0, 0, 2, 0, 4, 0, 2, 0, 0, 4, 2};
  default:
    cerr << "unexpected union " << u << endl;
    abort();
  }
}
// A degree-two word requires a cycle of cells. No rectangle may be
// present at all of them. Every word occurs at least twice, so two
// full levels cannot be common to all its cells either.
bool can_cover(Mask u) {
  for (int v = 0; v < words; v++)
    if (u & bit(v)) {
      Mask common = info[u].pair, full = info[u].full;
      for (Mask s : layers)
        if ((s & u) == s && (s & bit(v))) {
          common &= info[s].pair;
          full &= info[s].full;
        }
      if ((common && (info[u].low & bit(v))) || popcount(full) >= 2)
        return false;
    }
  return true;
}
constexpr int N =
    16; // All budgets are at most 15 and each cell costs at least one.
struct Cell {
  int r, c;
  Mask s;
};
struct Grid {
  Mask u;
  Prices p;
  vector<Mask> at[words];
  int count = 0, nr = 0, nc = 0;
  bool filled[N][N]{};
  Cell e[N];
  uint64_t nodes = 0;
  // An (A,row,column) core carrying both values of the same bit
  // extends by that bit to a four-dimensional witness.
  bool core(int i) const {
    if (count < 4 || popcount(info[e[count - 1].s].varying[i]) < 2)
      return false;
    Mask active[N];
    for (int k = 0; k < count; k++)
      active[k] = info[e[k].s].varying[i];
    while (true) {
      Mask row[N]{}, col[N]{}, r2[N]{}, c2[N]{};
      for (int k = 0; k < count; k++) {
        auto [r, c, s] = e[k];
        r2[r] |= row[r] & active[k];
        c2[c] |= col[c] & active[k];
        row[r] |= active[k];
        col[c] |= active[k];
      }
      bool changed = false;
      for (int k = 0; k < count; k++) {
        auto [r, c, s] = e[k];
        Mask next = active[k] & r2[r] & c2[c];
        if (popcount(next) < 2)
          next = 0;
        if (next != active[k])
          changed = true;
        active[k] = next;
      }
      // The old grid was core-free.
      if (!active[count - 1])
        return false;
      if (!changed)
        return true;
    }
  }
  // Test the forest for the pure bit pair. All mixed rectangles
  // are already handled by core(). This extra check is inexpensive.
  bool pure_cycle() const {
    auto [r, c, s] = e[count - 1];
    if (count < 4 || !(info[s].pair & 1))
      return false;
    Mask R = bit(r), C = 0;
    while (true) {
      Mask last = R;
      for (int k = 0; k < count - 1; k++)
        if (info[e[k].s].pair & 1) {
          if (R & bit(e[k].r))
            C |= bit(e[k].c);
          if (C & bit(e[k].c))
            R |= bit(e[k].r);
        }
      if (C & bit(c))
        return true;
      if (R == last)
        return false;
    }
  }
  // A search state keeps the number of unfilled units at each word.
  // A new cell supplies a required word on a specified line, on either
  // of two lines, or anywhere if it only has unmet demand.
  using Demand = array<int, words>;
  int lower(const Demand &d) const {
    int total = 0;
    for (int v = 0; v < words; v++)
      total += d[v] * p[v];
    return (total + 7) / 8;
  }
  Demand reduce(Demand d, Mask s) const {
    for (Mask t = s; t; t &= t - 1) {
      int v = countr_zero(t);
      d[v] = max(0, d[v] - (info[s].low & bit(v) ? 1 : 2));
    }
    return d;
  }
  bool solve(int rem, const Demand &d) {
    nodes++;
    if (lower(d) > rem)
      return false;
    if (count && (pure_cycle() || core(0) || core(1)))
      return false;
    Mask ur[N]{}, uc[N]{}, rr[N]{}, cc[N]{};
    for (int k = 0; k < count; k++) {
      auto [r, c, s] = e[k];
      rr[r] |= ur[r] & s;
      cc[c] |= uc[c] & s;
      ur[r] |= s;
      uc[c] |= s;
    }
    int x = -1, y = -1, w = -1, priority = 4;
    auto require = [&](int a, int b, Mask mask, int pr) {
      for (; mask; mask &= mask - 1) {
        int v = countr_zero(mask);
        if (pr < priority || (pr == priority && at[v].size() < at[w].size())) {
          x = a;
          y = b;
          w = v;
          priority = pr;
        }
      }
    };
    Mask needR = 0, needC = 0;
    for (int k = 0; k < count; k++) {
      auto [r, c, s] = e[k];
      if (info[s].low & ~rr[r])
        needR |= bit(r);
      if (info[s].low & ~cc[c])
        needC |= bit(c);
      require(r, -1, info[s].low & ~rr[r], 1);
      require(-1, c, info[s].low & ~cc[c], 1);
      require(r, c, s & ~(rr[r] | cc[c]), 2);
    }
    if (max(popcount(needR), popcount(needC)) > rem)
      return false;
    for (int v = 0; v < words; v++)
      if (d[v])
        require(-1, -1, bit(v), 3);
    if (w < 0)
      return true;
    if (rem <= 0)
      return false;
    assert(count < 15);
    int rows = nr, cols = nc;
    for (int i = 0; i <= rows; i++)
      for (int j = 0; j <= cols; j++) {
        if ((x >= 0 || y >= 0) && (x != i && y != j))
          continue;
        if (filled[i][j])
          continue;
        for (Mask s : at[w]) {
          int cost = info[s].cost;
          if (cost > rem)
            continue;
          auto next = reduce(d, s);
          if (lower(next) > rem - cost)
            continue;
          e[count++] = {i, j, s};
          filled[i][j] = true;
          nr = max(rows, i + 1);
          nc = max(cols, j + 1);
          if (solve(rem - cost, next))
            return true;
          count--;
          filled[i][j] = false;
          nr = rows;
          nc = cols;
        }
      }
    return false;
  }
  bool test(Mask mask, int budget) {
    p = prices(u = mask);
    Demand d{};
    for (int i = 0; i < words; i++) {
      assert(p[i] >= 0);
      if (u & bit(i))
        d[i] = 4;
    }
    for (Mask s : layers)
      if ((s & u) == s) {
        int z = 0;
        for (int v = 0; v < words; v++)
          if (s & bit(v))
            z += p[v] * (info[s].low & bit(v) ? 1 : 2);
        assert(z <= 8 * info[s].cost);
        if (lower(reduce(d, s)) + info[s].cost <= budget)
          for (int v = 0; v < words; v++)
            if (s & bit(v))
              at[v].push_back(s);
      }
    // The two cases which reach the search have a single full level.
    // Consequently no test for two full levels is needed there.
    if (lower(d) <= budget)
      assert(popcount(info[u].full) == 1);
    return solve(budget, d);
  }
};
int main() {
  initialize();
  assert(layers.size() == 495);
  int orbits = 0, cases = 0;
  for (Mask u : layers)
    if (bits(u) == 15 && canonical(u) == u) {
      orbits++;
      if (!can_cover(u))
        continue;
      cases++;
      int budget = 3 * info[u].cost - 4 * info[u].triples;
      assert(budget <= 15);
      Grid grid;
      bool found = grid.test(u, budget);
      cout << "union " << u << " budget " << budget << " nodes " << grid.nodes
           << " feasible " << found << endl;
      if (found)
        return 1;
    }
  assert(orbits == 21 && cases == 6);
  cout << "Verified 495 layers, 21 unions, 6 price checks." << endl;
}
