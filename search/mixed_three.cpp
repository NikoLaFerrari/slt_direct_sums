// Four nonbinary positions and three bits, with one ternary position
// distinguished. Run with mixed_three_prices.txt as the sole argument.
// The program regenerates every union, checks all integer prices, and
// tests every grid budget except the cases written to standard output.
// Feed that list to mixed_three.py to check the remaining refutations.
// The computation is single-threaded, with no cutoff.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <climits>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error "Verification requires assertions"
#endif
using namespace std;
using M = uint32_t;
constexpr int pairMask[3] = {3, 5, 6};
// Each byte corresponds to one level of A. sh[s][k] marks the k-sets
// shattered by the eight-bit mask s, in increasing order of bit set.
int sh[256][4]{};
int adj[24][4];
int bitadj[8];
M flag(int i) { return 1u << i; }
vector<array<int, 24>> sym;
void init() {
  for (int i = 0; i < 8; i++)
    for (int j = 0; j < 3; j++)
      bitadj[i] |= flag(i ^ (1 << j));
  for (M a = 0; a < 256; a++) {
    int idx[4]{};
    for (unsigned g = 1; g < 8; g++) {
      int p = popcount(g);
      M r = 0;
      for (M s = a; s; s &= s - 1)
        r |= flag(countr_zero(s) & g);
      if (popcount(r) == 1 << p)
        sh[a][p] |= 1 << idx[p];
      idx[p]++;
    }
  }
  for (int i = 0; i < 24; i++) {
    for (int j = 0; j < 3; j++)
      adj[i][j] = flag(i ^ (1 << j));
    for (int a = 0; a < 3; a++)
      if (i / 8 != a)
        adj[i][3] |= flag(i % 8 + 8 * a);
  }
  array<int, 3> p = {0, 1, 2};
  do {
    for (int flip = 0; flip < 8; flip++)
      for (int swap = 0; swap < 2; swap++) {
        array<int, 24> g{};
        for (int i = 0; i < 24; i++) {
          int j = i / 8;
          int c = flip;
          for (int l = 0; l < 3; l++)
            if (i >> l & 1)
              c ^= 1 << p[l];
          g[i] = c + 8 * (j < 2 ? j ^ swap : j);
        }
        sym.push_back(g);
      }
  } while (next_permutation(p.begin(), p.end()));
}
int degree(int i, M s) {
  int n = 0;
  for (auto u : adj[i])
    n += bool(u & s);
  return n;
}
// Levels 0 and 1 of the distinguished ternary position A must
// have an A move. Each word needs at least two ordinary moves.
M peel(M s) {
  for (;;) {
    M a = s;
    for (M t = s; t; t &= t - 1) {
      int i = countr_zero(t);
      if ((i < 16 && !(adj[i][3] & s)) || degree(i, s) < 2)
        a &= ~flag(i);
    }
    if (a == s)
      return s;
    s = a;
  }
}
M image(M s, const array<int, 24> &g) {
  M v = 0;
  for (; s; s &= s - 1)
    v |= flag(g[countr_zero(s)]);
  return v;
}
// Encode a mixed pair by the unordered pair of A-labels and the bit.
// A dimension two uses all three flags.
struct Layer {
  M u, d, t, q, p;
  int w, tb, tm;
};
Layer metrics(M s) {
  int a = s & 255, b = s >> 8 & 255, c = s >> 16;
  M q = sh[a | b | c][2], p = sh[a | b | c][3];
  int w = popcount(q), tb = p, tm = 0;
  int x[3] = {a, b, c};
  for (int h = 1; h <= 2; h++) {
    M mask = 0;
    int shift = 0, r = 0;
    for (int i = 0; i < 3; i++)
      for (int j = i + 1; j < 3; j++) {
        mask |= (sh[x[i]][h] & sh[x[j]][h]) << shift;
        shift += 3;
      }
    r = popcount(mask) - popcount(unsigned(sh[a][h] & sh[b][h] & sh[c][h]));
    if (h == 1)
      q |= mask << 3, w += r;
    else
      p |= mask << 1, tm = r;
  }
  M d = 0, t = 0;
  for (M g = s; g; g &= g - 1) {
    int v = countr_zero(g), z = degree(v, s);
    if (z == 2)
      d |= flag(v);
    if (z == 3)
      t |= flag(v);
  }
  return {s, d, t, q, p, w, tb, tm};
}
bool valid(M s) {
  M a = s & 255, b = s >> 8 & 255, c = s >> 16;
  return (sh[a][3] + sh[b][3] + sh[c][3] <= 1) && peel(s) == s;
}
// An ordinary degree-two word requires a cycle of cells. Each
// rectangle must therefore be absent at some layer carrying it.
// For a word of degree two or three the same holds for every
// three-position binary box, since it needs at least two cells.
// Test avoidance by deleting one pattern, then peeling.
bool possible(M s) {
  auto l = metrics(s);
  for (int k = 2; k <= 3; k++) {
    M need = l.d | (k == 2 ? 0 : l.t);
    if (!need)
      continue;
    M p = k == 2 ? l.q : l.p;
    for (M m = p; m; m &= m - 1) {
      int idx = countr_zero(m), z = idx - (k == 2 ? 3 : 1);
      int g = (k == 2 ? pairMask[idx % 3] : 7);
      vector<int> levels = {0, 1, 2};
      if (z >= 0) {
        levels.erase(levels.begin() + (2 - z / 3));
        g = k == 2 ? 1 << (z % 3) : pairMask[z % 3];
      }
      M missing = need;
      for (int pat = 0; pat < 8; pat++)
        if (!(pat & ~g)) {
          M v = 0;
          for (int i = 0; i < 8; i++)
            if ((i & g) == pat)
              v |= flag(i);
          if (z < 0)
            missing &= ~peel(s & ~(v * 0x010101u));
          else
            for (int i : levels)
              missing &= ~peel(s & ~(v << (i * 8)));
        }
      if (missing)
        return false;
    }
  }
  return true;
}

vector<M> unions() {
  vector<M> found;
  unsigned total = 0, orbits = 0, avoided = 0;
  // Swap levels 0 and 1 first to impose a<=b. The central level c
  // has to contain their symmetric difference. A candidate is retained
  // only if it is least among all images with the same ordering.
  for (int a = 0; a < 256; a++)
    for (int b = a; b < 256; b++) {
      int forced = a ^ b;
      for (int c = forced; c < 256; c = (c + 1) | forced) {
        M s = a + (b << 8) + (c << 16);
        if (!s || !valid(s))
          continue;
        total++;
        bool canon = true;
        for (auto &g : sym) {
          M v = image(s, g);
          if ((v & 255) > (v >> 8 & 255))
            continue;
          if (v < s) {
            canon = false;
            break;
          }
        }
        if (!canon)
          continue;
        orbits++;
        if (!possible(s))
          continue;
        avoided++;
        // A bit vertex of degree one would force all three remaining
        // tag moves at every lift and a common bit neighbor.
        int h = a | b | c;
        bool ok = true;
        for (int i = 0; i < 8; i++)
          if (h >> i & 1)
            if (popcount(unsigned(h & bitadj[i])) < 2)
              ok = false;
        if (ok)
          found.push_back(s);
      }
    }
  assert(total == 260009 && orbits == 6461 && avoided == 1935 &&
         found.size() == 1902);
  return found;
}
// Price data are proposals only. The inequality for every layer
// is checked before any bound is used.
constexpr int scale = 16384;
struct Prices {
  int price[32]{};
  int lookup[4][256]{};
  void settable() {
    for (int z = 0; z < 4; z++)
      for (int x = 1; x < 256; x++)
        lookup[z][x] =
            lookup[z][x & (x - 1)] + price[8 * z + countr_zero(unsigned(x))];
  }
  int sum(M a) const {
    return lookup[0][a & 255] + lookup[1][a >> 8 & 255] +
           lookup[2][a >> 16 & 255] + lookup[3][a >> 24];
  }
  int value(const Layer &l) const {
    return 4 * sum(l.u) - 3 * sum(l.d) - 2 * sum(l.t);
  }
};
Prices prices;
struct Demand {
  M u1, u2, u3, u4;
  int bound() const {
    return prices.sum(u1) + prices.sum(u2) + prices.sum(u3) + prices.sum(u4);
  }
  Demand add(const Layer &l) const {
    return {(u1 & ~l.u) | (u2 & l.d) | (u3 & l.t),
            (u2 & ~l.u) | (u3 & l.d) | (u4 & l.t), (u3 & ~l.u) | (u4 & l.d),
            u4 & ~l.u};
  }
};
vector<Layer> item;
// Branch on the first omitted word, protecting its predecessors.
// Peel only forced deletions, as for the union itself.
void listsub(M s, M keep) {
  if (!s)
    return;
  item.push_back(metrics(s));
  assert(item.back().w > 0);
  for (M g = s & ~keep; g; g &= g - 1) {
    M v = flag(countr_zero(g));
    M a = peel(s ^ v);
    if (!(keep & ~a))
      listsub(a, keep);
    keep |= v;
  }
}
vector<int> anchors;
vector<int> least;
int floor_rank = 0;
M plane = 0;
vector<int> by[32];
using Part = vector<int>;
unordered_map<uint64_t, int> tab;
struct Need {
  M u = 0, d = 0;
  int cost = 0;
};
// u contains the words already on one line and d those still
// needing a second copy. Relax future obligations to degree-two
// words only. The recursion enlarges u or decreases d at fixed u.
int cover(M u, M d) {
  if (!d)
    return 0;
  uint64_t key = uint64_t(u) << 32 | d;
  if (auto p = tab.find(key); p != tab.end())
    return p->second;
  int w = countr_zero(d), best = 100;
  for (int k : by[w]) {
    auto [x, y, t, q, p, c, tb, tm] = item[k];
    if (c >= best)
      break;
    M e = (d & ~x) | (y & ~u);
    int val = c + cover(u | x, e);
    best = min(best, val);
    if (best == 1)
      break;
  }
  return tab[key] = best;
}
Need add(Need s, int k, bool force) {
  auto &l = item[k];
  s.d = (s.d & ~l.u) | ((force ? l.u : l.d) & ~s.u);
  s.u |= l.u;
  s.cost = cover(s.u, s.d);
  return s;
}
constexpr int N = 5; // a spare index after the last column
int nrow = 3, ncol, cr, ccol, firstrow;
// The ternary grid has no forced labels in this relaxation.
// The other grid has one free label (0) on its ternary row tag,
// and no free labels on its four-valued column tag.
// An occurrence requiring both grid moves can pay one unit.
// With one compulsory move it can pay at most two.

Layer pay(Layer o, bool xr, bool xc) {
  if (xr && xc)
    o.d = o.u, o.t = 0;
  else if (xr || xc)
    o.t = o.u & ~o.d;
  return o;
}
Layer bill(Layer o, int i, int j) { return pay(o, i >= cr, j >= ccol); }

struct Edge {
  int r, c, k;
};
struct Grid {
  int nr = firstrow, nc = 0, n = 0, st = 0;
  Need row[N]{}, col[N]{};
  Edge es[12];
  int x[N][N]{};
  long long nodes = 0, tries = 0;
  int budget;
  Demand need{plane, plane, plane, plane}, saveD[12];

  int lowr = 0, lowc = 0;
  void put(int i, int j, int k, Need a, Need b) {
    assert(n < 12 && !x[i][j]);
    saveD[n] = need;
    need = need.add(bill(item[k], i, j));
    es[n++] = {i, j, k};
    x[i][j] = k + 1;
    st += item[k].w;
    nr = max(nr, i + 1);
    nc = max(nc, j + 1);
    lowr += a.cost - row[i].cost;
    lowc += b.cost - col[j].cost;
    row[i] = a;
    col[j] = b;
  }
  void pop(int i, int j, int r, int c, Need a, Need b) {
    st -= item[es[--n].k].w;
    need = saveD[n];
    x[i][j] = 0;
    nr = r;
    nc = c;
    lowr += a.cost - row[i].cost;
    lowc += b.cost - col[j].cost;
    row[i] = a;
    col[j] = b;
  }
  // Lower bounds on remaining cost from disjoint sets of slots.
  // A fresh line costs at least two, as every cost-one layer has
  // a degree-two word (checked explicitly when loading the layers).
  bool possible() {
    int cost = budget - st;
    if (need.bound() > scale * cost || max(lowr, lowc) > cost)
      return false;
    for (int p = 0; p < n; p++)
      if (row[es[p].r].cost + col[es[p].c].cost > cost)
        return false;
    for (int r = 0; r < nr; r++)
      if (row[r].d) {
        if (lowc + 2 > cost) {
          bool yes = false;
          for (int c = 0; c < nc; c++)
            if (!x[r][c])
              yes = true;
          if (!yes)
            return false;
        }
      }
    for (int c = 0; c < nc; c++)
      if (col[c].d) {
        if (lowr + 2 > cost) {
          bool yes = false;
          for (int r = 0; r < nr; r++)
            if (!x[r][c])
              yes = true;
          if (!yes)
            return false;
        }
      }
    return true;
  }
  // Pairs for which the new edge creates a cycle.
  M banned(int r, int c) {
    if (r == nr || c == nc)
      return 0;
    M reach[2 * N] = {};
    reach[r] = 4095;
    while (true) {
      int m = 0;
      for (int p = 0; p < n; p++) {
        auto [i, j, k] = es[p];
        M q = item[k].q;
        M a = reach[i], b = reach[N + j], v = (a ^ b) & q;
        if (v) {
          reach[i] |= v;
          reach[N + j] |= v;
          m++;
        }
      }
      if (!m)
        return reach[N + c];
    }
  }
  // Test the union of each row, and separately each column.
  // A pure bit triple cannot be repeated. For a bit pair the
  // bipartite graph between A and the line labels must be a forest.
  // Thus no two lines can share two full levels of A, and no three
  // lines can each have two or more full levels.
  bool violates(Need *rs, int n, int pos, M add) {
    int a = add & 255, b = add >> 8 & 255, c = add >> 16;
    bool pure = sh[a | b | c][3];
    int x = sh[a][2], y = sh[b][2], z = sh[c][2];
    int u = x & y, v = x & z, w = y & z;
    if (!(pure || u || v || w))
      return false;
    int six = 0;
    for (int i = 0; i < n; i++)
      if (i != pos) {
        M r = rs[i].u;
        if (pure && sh[(r | r >> 8 | r >> 16) & 255][3])
          return true;
        int X = sh[r & 255][2], Y = sh[r >> 8 & 255][2], Z = sh[r >> 16][2];
        if ((u & X & Y) || (v & X & Z) || (w & Y & Z))
          return true;
        int p = X & Y, q = X & Z, t = Y & Z;
        if (((u | v | w) & six & (p | q | t)))
          return true;
        six |= p | q | t;
      }
    return false;
  }
  // R at each edge is the subset of A giving both values of a bit.
  // With fewer than two labels the edge is absent from every 3-core.
  bool cube3() {
    if (n < 4)
      return false;
    auto last = item[es[n - 1].k].q;
    if (n > int(anchors.size()) && last < 8)
      return false;
    for (int dir = 0; dir < 3; dir++) {
      M f = (1u << 3 | 1u << 6 | 1u << 9) << dir;
      if (n > int(anchors.size()) && !(last & f))
        continue;
      unsigned char setA[12];
      int m = 0;
      for (int p = 0; p < n; p++) {
        M a = item[es[p].k].q & f;
        int s = (a & (1u << (dir + 3)) ? 3 : 0) |
                (a & (1u << (dir + 6)) ? 5 : 0) |
                (a & (1u << (dir + 9)) ? 6 : 0);
        setA[p] = s;
        m += bool(s);
      }
      if (m < 4)
        continue;
      while (m >= 4) {
        int r1[N]{}, c1[N]{}, r2[N]{}, c2[N]{};
        for (int p = 0; p < n; p++)
          if (setA[p]) {
            auto [r, c, k] = es[p];
            int a = setA[p];
            r2[r] |= r1[r] & a;
            c2[c] |= c1[c] & a;
            r1[r] |= a;
            c1[c] |= a;
          }
        bool changed = false;
        for (int p = 0; p < n; p++)
          if (setA[p]) {
            auto [r, c, k] = es[p];
            int a = setA[p] & r2[r] & c2[c];
            if (popcount(unsigned(a)) < 2)
              a = 0, m--;
            if (a != setA[p])
              setA[p] = a, changed = true;
          }
        if (n > int(anchors.size()) && !setA[n - 1])
          break;
        if (!changed)
          return true;
      }
    }
    return false;
  }
  struct Choice {
    int r, c, k;
    Need a, b;
  };
  // All possible additions meeting one obligation. A limit is
  // used only when comparing branching options. If reached, keep
  // the previously computed complete list instead.
  void opts(vector<Choice> &out, int t, int w, bool isrow,
            int limit = INT_MAX) {
    int q = isrow ? nc : nr;
    for (int l = 0; l <= q; l++) {
      int r = isrow ? t : l, c = isrow ? l : t;
      if (r >= nrow || c >= ncol || x[r][c])
        continue;
      if ((r == nr && lowr + 2 + st > budget) ||
          (c == nc && lowc + 2 + st > budget))
        continue;
      int rem = budget - st - max(lowr - row[r].cost, lowc - col[c].cost);
      if (rem <= 0)
        continue;

      int rc = 0, cc = 0;
      for (int z = 0; z < ncol; z++)
        rc += x[r][z] != 0;
      for (int z = 0; z < nrow; z++)
        cc += x[z][c] != 0;
      M ban = banned(r, c);
      if (ban == 4095)
        continue;
      for (int k : by[w]) {
        auto &o = item[k];
        if (o.w > rem)
          break;
        if (least[k] < floor_rank)
          continue;
        if (o.q & ban)
          continue;

        if (rc == ncol - 1 &&
            ((row[r].d & ~o.u) || ((c >= ccol ? o.u : o.d) & ~row[r].u)))
          continue;
        if (cc == nrow - 1 &&
            ((col[c].d & ~o.u) || ((r >= cr ? o.u : o.d) & ~col[c].u)))
          continue;
        tries++;
        if (need.add(bill(o, r, c)).bound() > (budget - st - o.w) * scale)
          continue;
        Need a = add(row[r], k, c >= ccol);
        if (a.cost + lowr - row[r].cost + st + o.w > budget)
          continue;
        Need b = add(col[c], k, r >= cr);
        if (b.cost + lowc - col[c].cost + st + o.w > budget)
          continue;
        if (a.cost + b.cost + st + o.w > budget)
          continue;
        if (violates(row, nr, r, a.u) || violates(col, nc, c, b.u))
          continue;
        out.push_back({r, c, k, a, b});
        if (int(out.size()) >= limit)
          return;
      }
    }
  }
  // First meet single-direction obligations. Then meet any
  // degree-three obligations, using either grid direction. Last,
  // choose any word that has not yet received four units.
  bool dfs() {
    nodes++;
    if (!possible() || cube3())
      return false;
    if (n >= nrow * ncol - 1) {
      if (n == nrow * ncol && need.u1)
        return false;
      // With one edge left, its maximum useful contribution at a word
      // of degree at most 3 or 2 in U is only two or one, respectively.
      for (M g = need.u2; g; g &= g - 1) {
        int w = countr_zero(g);
        int d = 0;
        d = degree(w, plane);
        if (d == 2 || (d == 3 && (need.u3 >> w & 1)))
          return false;
      }
    }
    vector<Choice> cmd, cur;
    bool fixed = false;
    vector<array<int, 4>> tasks;
    for (int p = 0; p < nr + nc; p++) {
      bool rr = p < nr;
      int r = rr ? p : p - nr;
      Need a = rr ? row[r] : col[r];
      if (!a.d)
        continue;
      M key = a.d;
      int best = -1;
      for (M g = key; g; g &= g - 1) {
        int w = countr_zero(g);
        if (best < 0 || by[w].size() < by[best].size())
          best = w;
      }
      tasks.push_back({a.cost * 1000 + int(by[best].size()), r, best, int(rr)});
    }
    sort(tasks.begin(), tasks.end());
    int tests = 0;
    for (auto [prio, i, w, rr] : tasks) {
      cur.clear();
      opts(cur, i, w, rr, fixed ? int(cmd.size()) : INT_MAX);
      if (cur.empty())
        return false;
      if (!fixed || cur.size() < cmd.size()) {
        cmd.swap(cur);
        fixed = true;
      }
      if (cmd.size() == 1 || ++tests >= 5)
        break;
    }
    if (!fixed) {
      for (int p = 0; p < n; p++) {
        auto [i, j, k] = es[p];
        M missing = item[k].t;
        for (int q = 0; q < n; q++)
          if (q != p && (es[q].r == i || es[q].c == j))
            missing &= ~item[es[q].k].u;
        if (missing) {
          int w = countr_zero(missing);
          opts(cmd, i, w, true);
          opts(cmd, j, w, false);
          if (cmd.empty())
            return false;
          fixed = true;
          break;
        }
      }
    }
    if (!fixed && need.u1) {
      M z = need.u1;
      int best = countr_zero(z);
      for (; z; z &= z - 1)
        if (by[countr_zero(z)].size() < by[best].size())
          best = countr_zero(z);
      for (int i = 0; i <= nr; i++)
        opts(cmd, i, best, true);
      if (cmd.empty())
        return false;
      fixed = true;
    }
    if (!fixed) {
      cout << "FOUND " << st << " cost grid " << nr << " " << nc << endl;
      for (int i = 0; i < nr; i++) {
        for (int j = 0; j < nc; j++)
          cout << (x[i][j] ? item[x[i][j] - 1].u : 0) << " ";
        cout << "\n";
      }
      return true;
    }
    for (auto [r, c, k, a, b] : cmd) {
      int orr = nr, occ = nc;
      auto va = row[r], vb = col[c];
      put(r, c, k, a, b);
      if (dfs())
        return true;
      pop(r, c, orr, occ, va, vb);
    }
    return false;
  }
  bool solve(Part p, Part q, int w) {
    budget = w;
    for (int i = 0; i < int(anchors.size()); i++) {
      int r = p[i], c = q[i], k = anchors[i];
      if (r >= nrow || c >= ncol || (banned(r, c) & item[k].q))
        return false;
      if (need.add(bill(item[k], r, c)).bound() >
          (budget - st - item[k].w) * scale)
        return false;
      Need a = add(row[r], k, c >= ccol), b = add(col[c], k, r >= cr);
      if (violates(row, nr, r, a.u) || violates(col, nc, c, b.u))
        return false;
      put(r, c, k, a, b);
    }
    return dfs();
  }
};

vector<Part> parts(int n) {
  if (!n)
    return {{}};
  vector<Part> ps;
  for (auto p : parts(n - 1)) {
    int hi = 0;
    for (int x : p)
      hi = max(hi, x + 1);
    for (int j = 0; j <= hi; j++) {
      p.push_back(j);
      ps.push_back(p);
      p.pop_back();
    }
  }
  return ps;
}

uint64_t nodes = 0, tries = 0, priced = 0;
// A representative of every solution can be chosen to minimize
// the smallest layer index used from the first mandatory list.
// least[k] tests whether a symmetry preserving U could lower it.
void verify_grid(M s, int w, bool mixed, const vector<Layer> &data) {
  plane = s;
  ncol = mixed ? 4 : 3;
  cr = mixed ? 1 : 3;
  ccol = mixed ? 0 : 3;
  firstrow = mixed ? 1 : 0;
  for (auto &v : by)
    v.clear();
  item.clear();
  tab.clear();
  assert(w <= 27);
  if (4 * prices.sum(plane) > w * scale) {
    priced++;
    return;
  }
  for (auto l : data)
    if (l.w <= w &&
        Demand{plane, plane, plane, plane}.add(pay(l, false, mixed)).bound() <=
            (w - l.w) * scale)
      item.push_back(l);
  sort(item.begin(), item.end(),
       [](auto a, auto b) { return tie(a.w, a.u) < tie(b.w, b.u); });
  for (int k = 0; k < int(item.size()); k++)
    for (M z = item[k].u; z; z &= z - 1)
      by[countr_zero(z)].push_back(k);
  vector<vector<int>> mandatory;
  auto pu = metrics(plane);
  for (M m = plane; m; m &= m - 1) {
    int i = countr_zero(m), n = degree(i, plane);
    if (by[i].empty()) {
      return;
    }
    mandatory.push_back(by[i]);
    if (n > 3)
      continue;
    for (M g = (n == 2 ? pu.q : pu.p); g; g &= g - 1) {
      M s = flag(countr_zero(g));
      vector<int> opts;
      for (int k : by[i])
        if (!((n == 2 ? item[k].q : item[k].p) & s))
          opts.push_back(k);
      if (opts.empty()) {
        return;
      }
      mandatory.push_back(move(opts));
    }
  }
  auto cmp = [](const auto &a, const auto &b) {
    return a.size() != b.size() ? a.size() < b.size() : a < b;
  };
  sort(mandatory.begin(), mandatory.end(), cmp);
  assert(!mandatory.empty());
  int lim = int(item.size());
  least.assign(lim, lim);
  unordered_map<M, int> ids;
  for (int k : mandatory.front())
    ids[item[k].u] = k;
  for (auto &g : sym) {
    if (image(plane, g) != plane)
      continue;
    for (int k = 0; k < lim; k++)
      if (auto p = ids.find(image(item[k].u, g)); p != ids.end())
        least[k] = min(least[k], p->second);
  }
  vector<vector<int>> starts;
  function<void(vector<int>, int)> branch = [&](vector<int> chosen, int spent) {
    if (spent > w)
      return;
    for (auto &opts : mandatory) {
      if (any_of(chosen.begin(), chosen.end(), [&](int k) {
            return binary_search(opts.begin(), opts.end(), k);
          }))
        continue;
      if (chosen.empty() ||
          (chosen.size() < (plane == 462607 ? 1u : 5u) && opts.size() <= 12)) {
        for (int k : opts) {
          if (spent + item[k].w > w)
            break;
          chosen.push_back(k);
          branch(chosen, spent + item[k].w);
          chosen.pop_back();
        }
        return;
      }
      if (spent + item[opts[0]].w > w)
        return;
      break;
    }
    sort(chosen.begin(), chosen.end());
    starts.push_back(chosen);
  };
  branch({}, 0);
  sort(starts.begin(), starts.end());
  starts.erase(unique(starts.begin(), starts.end()), starts.end());

  for (auto &seed : starts) {
    anchors = seed;
    floor_rank = lim;
    for (int k : seed)
      if (ids.count(item[k].u))
        floor_rank = min(floor_rank, k);
    if (any_of(seed.begin(), seed.end(),
               [](int k) { return least[k] < floor_rank; }))
      continue;
    auto ps = parts(anchors.size() + firstrow), qs = parts(anchors.size());
    if (firstrow)
      for (auto &p : ps)
        p.erase(p.begin());

    for (auto &p : ps)
      for (auto &q : qs) {
        if ((nrow == ncol && q < p) ||
            *max_element(p.begin(), p.end()) >= nrow ||
            *max_element(q.begin(), q.end()) >= ncol)
          continue;
        set<pair<int, int>> pairs;
        for (int i = 0; i < int(anchors.size()); i++)
          pairs.insert({p[i], q[i]});
        if (pairs.size() != anchors.size())
          continue;

        Grid grid;
        bool good = grid.solve(p, q, w);
        nodes += grid.nodes;
        tries += grid.tries;
        if (good) {
          cerr << "Unexpected grid at " << plane << " budget " << w
               << " columns " << ncol << endl;
          abort();
        }
      }
  }
}

// These exceptional masks are sent to the separate proof checker.
// The budgets are always recomputed, including those for the list.
const set<M> sat33 = {1802111, 1826783, 2064247, 2080699, 4144923, 4144925,
                      4159327, 4161367, 4161372, 4161373, 4161375, 8345407,
                      8346943, 8347455, 8355611, 8355627, 8355630, 16718619};
const set<M> sat34 = {1785663, 1793887, 4144923, 4144925, 16718619};

int main(int argc, char **argv) {
  if (argc != 2) {
    cerr << "Expected mixed_three_prices.txt" << endl;
    return 2;
  }
  init();
  auto masks = unions();
  ifstream in(argv[1]);
  assert(in);
  unsigned sent = 0, done = 0;
  uint64_t count = 0;
  for (M s : masks) {
    M key = 0;
    in >> key;
    assert(in && key == s);
    item.clear();
    listsub(s, 0);
    vector<Layer> data;
    data.swap(item);
    count += data.size();
    auto u = metrics(s);
    for (bool mixed : {false, true}) {
      prices = {};
      for (M g = s; g; g &= g - 1) {
        int &v = prices.price[countr_zero(g)];
        in >> v;
        assert(in && 0 <= v && v <= 10 * scale);
      }
      prices.settable();
      for (auto l : data) {
        assert(l.w > 0 && (l.w > 1 || l.d));
        assert(prices.value(pay(l, false, mixed)) <= l.w * scale);
      }
      int budget = u.w + (mixed ? 15 : 13) - 4 * u.tb - 2 * u.tm;
      if (!mixed)
        budget = max(budget, 3 * u.w - 6 * u.tb - 2 * u.tm);
      if ((mixed ? sat34 : sat33).contains(s)) {
        cout << (mixed ? "TTQ" : "TTT") << " " << s << " " << budget << endl;
        sent++;
      } else
        verify_grid(s, budget, mixed, data);
    }
    if (++done % 50 == 0)
      cerr << "Checked " << done << " unions, " << nodes << " nodes" << endl;
  }
  in >> ws;
  assert(in.eof());
  assert(sent == sat33.size() + sat34.size());
  cerr << "Verified " << masks.size() << " unions, " << count << " layers, "
       << priced << " price bounds, " << nodes << " nodes, " << tries
       << " candidates, " << sent << " SAT cases." << endl;
}
