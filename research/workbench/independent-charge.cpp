// Five binary inputs and three unrestricted tag alphabets.
// Compile with a C++20 compiler and -O3 -pthread. Run with the path to
// five_bit_prices.txt and optionally a positive number of worker threads.
// All assertions form part of the proof check. There are no time limits.
#include "five_bit_cube.hpp"
#include <atomic>
#include <climits>
#include <fstream>
#include <functional>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <tuple>
#include <unordered_map>
#ifdef NDEBUG
#error "Verification requires assertions"
#endif
using M = Mask;
const Cube cube;

// u is the set of words. d and t mark words of degree 2 and 3.
// q is the set of shattered pairs. The cost w equals its size.
struct Layer {
  M u, d, t, q;
  int w;
};

// The input is just a list of proposed integer prices. We verify the
// weighted inequality on every individual layer before using any price.
// Each byte table gives a sum of word prices on eight consecutive bits.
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
thread_local Prices prices;
// u_i marks the words still requiring at least i units of coverage.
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

// Each worker checks a single union at a time. Nothing in this scratch
// space carries mathematical information from one test into the next.
thread_local vector<Layer> item;
thread_local vector<int> anchors, least;
thread_local int floor_rank;
thread_local M plane;
thread_local vector<M> triples;
bool triple_shattered(M s, M g) {
  M a = 0;
  for (; s; s &= s - 1)
    a |= bit(countr_zero(s) & g);
  return popcount(a) == 8;
}
thread_local vector<int> by[32];
using Part = vector<int>;
thread_local unordered_map<uint64_t, int> tab;

// A row (or column) of the grid has union u. Each word in d still
// needs another occurrence there because its first layer gave degree 2.
struct Need {
  M u = 0, d = 0;
  int cost = 0;
};
// Exact optimum in a relaxation with no limit on future cells in this
// row and no conditions on the other rows. Each call either enlarges u
// or leaves it unchanged and strictly shrinks d.
int cover(M u, M d) {
  if (!d)
    return 0;
  uint64_t key = uint64_t(u) << 32 | d;
  if (auto p = tab.find(key); p != tab.end())
    return p->second;
  int w = countr_zero(d), best = 100;
  for (int k : by[w]) {
    auto [x, y, t, q, c] = item[k];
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
Need add(Need s, int k) {
  auto &l = item[k];
  s.d = (s.d & ~l.u) | (l.d & ~s.u);
  s.u |= l.u;
  s.cost = cover(s.u, s.d);
  return s;
}
// Every occupied cell costs at least one. All budgets are below 40,
// so one spare index is always available to introduce a fresh label.
constexpr int N = 41;
struct Edge {
  int r, c, k;
};
template <bool Small> struct Grid {
  int nr = 0, nc = 0, n = 0, st = 0;
  Need row[N]{}, col[N]{};
  Edge es[N];
  int x[N][N]{};
  long long nodes = 0, tries = 0;
  int budget;
  Demand need{plane, plane, plane, plane}, saveD[N];

  int lowr = 0, lowc = 0;
  void put(int i, int j, int k, Need a, Need b) {
    assert(n < 40 && !x[i][j]);
    saveD[n] = need;
    need = need.add(item[k]);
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
  // Sum lower bounds on disjoint sets of future slots. The row and
  // column through an already filled slot are disjoint for this purpose.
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
    reach[r] = 1023;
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
  // Two distinct rows cannot both cover all patterns of any triple.
  bool violates(Need *rs, int n, int pos, M add) {
    for (auto g : triples) {
      if (!triple_shattered(add, g))
        continue;
      for (int i = 0; i < n; i++)
        if (i != pos && triple_shattered(rs[i].u, g))
          return true;
    }
    return false;
  }
  struct Choice {
    int r, c, k;
    Need a, b;
  };
  // Enumerate all ways to supply a word on this row or column.
  // Empty labels are interchangeable. If an earlier choice already has
  // fewer options, stop counting and branch on that earlier choice.
  void opts(vector<Choice> &out, int t, int w, bool isrow,
            int limit = INT_MAX) {
    int q = isrow ? nc : nr;
    for (int l = 0; l <= q; l++) {
      int r = isrow ? t : l, c = isrow ? l : t;
      if ((Small && (r >= 3 || c >= 3)) || x[r][c])
        continue;
      if ((r == nr && lowr + 2 + st > budget) ||
          (c == nc && lowc + 2 + st > budget))
        continue;
      int rem = budget - st - max(lowr - row[r].cost, lowc - col[c].cost);
      if (rem <= 0)
        continue;

      int rc = 0, cc = 0;
      if constexpr (Small)
        for (int z = 0; z < 3; z++) {
          rc += x[r][z] != 0;
          cc += x[z][c] != 0;
        }
      M ban = banned(r, c);
      if (ban == 1023)
        continue;
      for (int k : by[w]) {
        auto &o = item[k];
        if (o.w > rem)
          break;
        if (least[k] < floor_rank)
          continue;
        if (o.q & ban)
          continue;

        if (rc == 2 && ((row[r].d & ~o.u) || (o.d & ~row[r].u)))
          continue;
        if (cc == 2 && ((col[c].d & ~o.u) || (o.d & ~col[c].u)))
          continue;
        tries++;
        if (need.add(o).bound() > (budget - st - o.w) * scale)
          continue;
        Need a = add(row[r], k);
        if (a.cost + lowr - row[r].cost + st + o.w > budget)
          continue;
        Need b = add(col[c], k);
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
  bool dfs() {
    nodes++;
    if (!possible())
      return false;
    if (Small && n >= 8) {
      if (n == 9 && need.u1)
        return false;
      // With one edge left, its maximum useful contribution at a word
      // of degree at most 3 or 2 in U is only two or one, respectively.
      for (M g = need.u2; g; g &= g - 1) {
        int w = countr_zero(g);
        int d = 0;
        for (int z = 0; z < 5; z++)
          d += (plane >> (w ^ (1 << z))) & 1;
        if (d == 2 || (d == 3 && (need.u3 >> w & 1)))
          return false;
      }
    }
    vector<Choice> cmd, cur;
    bool fixed = false;
    vector<array<int, 4>> tasks;
    // First meet a degree-two obligation. Comparing at most five
    // tasks affects only the branching order, never the chosen options.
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
    // If those are all met, a degree-three word may still need
    // one move, in either of the tag directions.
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
    // Finally every word of the requested union needs four units.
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
      if ((Small && (r >= 3 || c >= 3)) || (banned(r, c) & item[k].q))
        return false;
      if (need.add(item[k]).bound() > (budget - st - item[k].w) * scale)
        return false;
      Need a = add(row[r], k), b = add(col[c], k);
      if (violates(row, nr, r, a.u) || violates(col, nc, c, b.u))
        return false;
      put(r, c, k, a, b);
    }
    return dfs();
  }
};

// All partitions of the anchors into rows, in order of first use.
// Independent partitions into columns give every possible placement.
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

// Enumerate the nonempty minimum-degree-two subsets. Branch on the
// first excluded word, keeping its predecessors. Peel every vertex of
// degree below two. No eligible subset is lost by such a deletion.
void layers(M s, M keep, vector<Layer> &data) {
  if (!s)
    return;
  M q = cube.shattered(s, 2), d = s ^ cube.degree(s, 3), t = 0;
  for (M g = s & ~d; g; g &= g - 1) {
    int v = countr_zero(g);
    if (popcount(cube.adjacent[v] & s) == 3)
      t |= bit(v);
  }
  assert(q);
  Layer layer = {s, d, t, q, popcount(q)};
  assert(prices.value(layer) <= scale * layer.w);
  data.push_back(layer);
  for (M g = s & ~keep; g; g &= g - 1) {
    M v = bit(countr_zero(g)), r = s ^ v;
    for (;;) {
      M a = cube.degree(r, 2);
      if (a == r)
        break;
      r = a;
    }
    if (!(keep & ~r))
      layers(r, keep, data);
    keep |= v;
  }
}
struct Stats {
  uint64_t tests = 0, priced = 0, runs = 0, nodes = 0, tries = 0;
  void add(Stats s) {
    tests += s.tests;
    priced += s.priced;
    runs += s.runs;
    nodes += s.nodes;
    tries += s.tries;
  }
};

template <bool Small>
void check(const vector<Layer> &data, int w, Stats &stats) {
  assert(w < 40);
  ++stats.tests;
  if (4 * prices.sum(plane) > w * scale) {
    ++stats.priced;
    return;
  }
  item.clear();
  tab.clear();
  for (auto &v : by)
    v.clear();
  // Discard a layer if the residual price alone exceeds the budget.
  for (auto l : data)
    if (l.w <= w &&
        Demand{plane, plane, plane, plane}.add(l).bound() <= (w - l.w) * scale)
      item.push_back(l);
  sort(item.begin(), item.end(),
       [](auto a, auto b) { return tie(a.w, a.u) < tie(b.w, b.u); });
  for (int k = 0; k < int(item.size()); k++)
    for (M z = item[k].u; z; z &= z - 1)
      by[countr_zero(z)].push_back(k);
  // At a word of degree i=2 or 3 in the union, every i-bit set
  // must fail to be shattered in some layer containing that word.
  // Other words simply have to occur.
  vector<vector<int>> mandatory;
  for (M m = plane; m; m &= m - 1) {
    int i = countr_zero(m), n = 0;
    for (int j = 0; j < 5; j++)
      n += (plane >> (i ^ (1 << j))) & 1;
    if (n > 3) {
      if (by[i].empty())
        return;
      mandatory.push_back(by[i]);
      continue;
    }
    for (M g = 1; g < 32; g++)
      if (popcount(g) == n) {
        vector<int> opts;
        for (int k : by[i]) {
          M z = 0;
          for (M s = item[k].u; s; s &= s - 1)
            z |= 1u << (countr_zero(s) & g);
          if (popcount(z) != 1 << n)
            opts.push_back(k);
        }
        if (opts.empty())
          return;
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

  // By a bit symmetry preserving U, minimize the index of the first
  // layer present from the first mandatory list. least[k] tests whether
  // an image of layer k would give a still smaller such index.
  for (const auto &table : cube.moves) {
    auto image = [&](M x) {
      M res = 0;
      for (; x; x &= x - 1)
        res |= bit(table[countr_zero(x)]);
      return res;
    };
    if (image(plane) != plane)
      continue;
    for (int k = 0; k < lim; k++)
      if (auto p = ids.find(image(item[k].u)); p != ids.end())
        least[k] = min(least[k], p->second);
  }
  // Place one mandatory layer, optionally more when a short list is
  // available. The grid search handles everything left unspecified.
  vector<vector<int>> starts;
  function<void(vector<int>, int)> branch = [&](vector<int> chosen, int spent) {
    if (spent > w)
      return;
    for (auto &opts : mandatory) {
      if (any_of(chosen.begin(), chosen.end(), [&](int k) {
            return binary_search(opts.begin(), opts.end(), k);
          }))
        continue;
      if (chosen.empty() || (chosen.size() < 5 && opts.size() <= 12)) {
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
    assert(floor_rank < lim);
    floor_rank = 0;
    if (any_of(seed.begin(), seed.end(),
               [](int k) { return least[k] < floor_rank; }))
      continue;
    auto ps = parts(anchors.size());
    for (auto &p : ps)
      for (auto &q : ps) {
        if (q < p)
          continue; // exchange the two tag axes
        if (Small && (*max_element(p.begin(), p.end()) >= 3 ||
                      *max_element(q.begin(), q.end()) >= 3))
          continue;
        set<pair<int, int>> pairs;
        for (int i = 0; i < int(anchors.size()); i++)
          pairs.insert({p[i], q[i]});
        if (pairs.size() != anchors.size())
          continue;
        Grid<Small> grid;
        if (grid.solve(p, q, w)) {
          cerr << "Unexpected grid for union " << plane << ", budget " << w
               << ", ternary " << Small << endl;
          abort();
        }
        ++stats.runs;
        stats.nodes += grid.nodes;
        stats.tries += grid.tries;
      }
  }
}

// A triangle and a disjoint edge have degrees 1,1,2,2,2 and the
// two vertices of degree one are adjacent. Check both conditions.
bool exceptional() {
  if (triples.size() != 4)
    return false;
  array<int, 5> deg{};
  for (M t : triples)
    for (int i = 0; i < 5; i++)
      deg[i] += !(t & bit(i));
  M endpoints = 0;
  for (int i = 0; i < 5; i++)
    if (deg[i] == 1)
      endpoints |= bit(i);
  sort(deg.begin(), deg.end());
  return deg == array<int, 5>{1, 1, 2, 2, 2} &&
         find(triples.begin(), triples.end(), 31u ^ endpoints) != triples.end();
}
struct Case {
  int t;
  M u;
  array<int, 32> weights{};
};
struct Result {
  Stats all, small;
  uint64_t layers = 0;
};
Result verify(const Case &job) {
  plane = job.u;
  copy(job.weights.begin(), job.weights.end(), prices.price);
  prices.settable();
  triples.clear();
  for (M g = 1; g < 32; g++)
    if (popcount(g) == 3 && triple_shattered(plane, g))
      triples.push_back(g);
  int t = job.t, j = popcount(cube.shattered(plane, 2));
  assert(int(triples.size()) == t);
  vector<Layer> data;
  layers(plane, 0, data);
  Result r;
  r.layers = data.size();
  // z = W - 3j + 2t. Check z >= ceil(7-5t/2).
  int general = 7 - 5 * t / 2;
  constexpr int stronger[] = {10, 8, 6, 2, -2, -4, -5};
  int ternary = stronger[t] - int(exceptional());
  assert(ternary >= general);
  // At t=0 we check the sharp bound W >= 40 even without a cap.
  if (t == 0)
    general = 10;
  check<false>(data, 3 * j + general - 2 * t - 1, r.all);
  if (ternary > general)
    check<true>(data, 3 * j + ternary - 2 * t - 1, r.small);
  return r;
}
// Verify the finite arithmetic for the restricted three-by-three grid.
// At most one label may attain the exceptional bound at t=4.
int minimum(int q, int left, bool used) {
  if (!q)
    return 0;
  int best = INT_MAX;
  constexpr int b[] = {10, 8, 6, 2, -2, -4, -5, -10, -10, -10, -10};
  for (int t = 0; t <= left; t++) {
    int disc = (t == 4 && !used);
    best = min(best, b[t] - disc + minimum(q - 1, left - t, used || disc));
  }
  return best;
}

int main(int argc, char **argv) {
  if (argc < 2 || argc > 4) {
    cerr << "Usage: charge path/to/five_bit_prices.txt [threads "
            "[single-mask]]\n";
    return 2;
  }
  int jobs = argc >= 3 ? stoi(argv[2]) : 1;
  assert(jobs >= 1);
  M single = argc == 4 ? stoul(argv[3]) : 0;
  assert(argc < 4 || single);
  // A single case is available for diagnostics. A full run checks the
  // entire enumeration and requires a one-to-one match to the file.
  array<set<M>, 7> sets;
  if (!single) {
    sets = cube.enumerate<6>();
    constexpr size_t counts[] = {2, 22, 130, 623, 1218, 2823, 4244};
    for (int t = 0; t <= 6; t++)
      assert(sets[t].size() == counts[t]);
    cerr << "Verified the 9,062 orbits.\n";
  }
  ifstream f(argv[1]);
  assert(f.good());
  string line;
  vector<Case> work;
  while (getline(f, line)) {
    istringstream input(line);
    Case a{};
    input >> a.t >> a.u;
    assert(input && a.t >= 0 && a.t <= 6 && a.u);
    if (single && a.u != single)
      continue;
    if (!single)
      assert(sets[a.t].erase(a.u) == 1);
    for (M m = a.u; m; m &= m - 1) {
      int &p = a.weights[countr_zero(m)];
      input >> p;
      assert(input && p >= 0 && p <= 10 * scale);
    }
    string extra;
    assert(!(input >> extra));
    work.push_back(a);
  }
  for (const auto &s : sets)
    assert(s.empty());
  assert(work.size() == (single ? 1 : 9062));
  // Put a few slow cases first to reduce idle time in parallel runs.
  const set<M> slow{996159,   1013631,  28049291, 28036591, 56077311,
                    54482815, 28049323, 28049195, 20949951};
  stable_partition(work.begin(), work.end(),
                   [&](const Case &a) { return slow.contains(a.u); });
  vector<Result> results(work.size());
  atomic<size_t> next{0}, done{0};
  mutex output;
  auto run = [&]() {
    for (;;) {
      size_t i = next++;
      if (i >= work.size())
        return;
      results[i] = verify(work[i]);
      size_t n = ++done;
      if (n % 1000 == 0 || slow.contains(work[i].u)) {
        lock_guard<mutex> lock(output);
        cerr << n << "/" << work.size() << " completed, including " << work[i].u
             << endl;
      }
    }
  };
  vector<thread> pool;
  for (int k = 0; k < jobs; k++)
    pool.emplace_back(run);
  for (auto &th : pool)
    th.join();
  assert(done == work.size());
  if (single) {
    cout << "Single mask only: " << single << " verified.\n";
    return 0;
  }
  array<Result, 7> total{};
  for (size_t i = 0; i < work.size(); i++) {
    auto &sum = total[work[i].t];
    auto r = results[i];
    sum.layers += r.layers;
    sum.all.add(r.all);
    sum.small.add(r.small);
  }
  cout << "t layers general price_only grids nodes trials ternary price_only "
          "grids nodes trials\n";
  for (int i = 0; i <= 6; i++) {
    cout << i << " " << total[i].layers;
    for (auto s : {total[i].all, total[i].small})
      cout << " " << s.tests << " " << s.priced << " " << s.runs << " "
           << s.nodes << " " << s.tries;
    cout << "\n";
  }
  assert(minimum(3, 10, false) > 0 && minimum(4, 10, false) > 8);
  cout << "Restricted lower bounds for q=3,4 are " << minimum(3, 10, false)
       << " " << minimum(4, 10, false) << ".\n";
  cout << "All 9,062 orbits verified.\n";
}
