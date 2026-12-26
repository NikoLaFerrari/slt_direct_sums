// Standalone verifier for the finite eight-input DS construction.
// c++ -std=c++20 -O3 verify_eight.cpp -o verify_eight
// ./verify_eight < eight.dat
// Add --all to project the expanded marginal to all 35 four-input sets.
// There is also one constant input. No nonempty pseudocube can retain it.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

using Edge = array<int, 2>;
using Graph = vector<Edge>;
using Cell = array<int, 3>;
using Row = array<uint16_t, 7>;
using u32 = uint32_t;
using u64 = uint64_t;
void check(bool yes, const char *why) {
  if (!yes)
    throw runtime_error(why);
}
int number() {
  int a = 0;
  check(bool(cin >> a) && a >= 0 && a < 65536, "expected a 16-bit integer");
  return a;
}
vector<int> read_list() {
  vector<int> v(number());
  for (int &x : v)
    x = number();
  return v;
}
Graph readgraph() {
  Graph g(number());
  for (auto &[x, y] : g) {
    x = number();
    y = number();
    check(x != y, "loop");
  }
  return g;
}
struct Part {
  int shift;
  array<vector<int>, 2> path;
};
struct Copies {
  Graph g;
  vector<vector<int>> paths;
  int ne, nv = 0;
  int edge(int a, int e) const {
    check(0 <= e && e < ne, "bad old edge");
    return a * ne + e;
  }
  Copies(const Graph &old, int m, const vector<Part> &parts, int side)
      : paths(m), ne(int(old.size())) {
    for (auto [x, y] : old)
      nv = max({nv, x + 1, y + 1});
    check(1LL * nv * m < 65536 &&
              1LL * m * (ne + 1 + int(parts.size())) < 32768,
          "table too large for this implementation");
    for (int a = 0; a < m; a++)
      for (auto [x, y] : old)
        g.push_back({1 + nv * a + x, 1 + nv * a + y});
    for (int a = 0; a < m; a++) {
      int v = 0;
      auto connector = [&](int w) {
        check(v != w, "loop on connector");
        paths[a].push_back(int(g.size()));
        g.push_back({v, w});
        v = w;
      };
      for (const auto &part : parts) {
        const vector<int> &seg = part.path[side];
        int b = (a + part.shift) % m;
        check(!seg.empty(), "empty path segment");
        auto [x, y] = g.at(edge(b, seg.front()));
        if (seg.size() > 1) {
          auto [p, q] = g.at(edge(b, seg[1]));
          if (p == x || q == x)
            swap(x, y);
        }
        connector(x);
        for (int j : seg) {
          int e = edge(b, j);
          auto [s, t] = g.at(e);
          check(v == s || v == t, "disconnected path segment");
          v = s + t - v;
          paths[a].push_back(e);
        }
      }
      connector(1 + nv * a);
    }
  }
};
struct Input {
  int m = number();
  Graph g = readgraph(), k = readgraph();
  vector<Cell> seed;
  vector<array<vector<int>, 2>> strips;
  vector<Part> parts;
  Input() : seed(number()) {
    check(m > 0, "empty index set");
    for (auto &c : seed)
      for (int &a : c)
        a = number();
    strips.resize(number());
    for (auto &s : strips) {
      s[0] = read_list();
      s[1] = read_list();
    }
    parts.resize(number());
    for (auto &p : parts) {
      p.shift = number();
      p.path = {read_list(), read_list()};
    }
    string trailing;
    check(!(cin >> trailing) && cin.eof(), "unexpected input");
  }
  vector<Cell> expand(const Copies &a, const Copies &b) const {
    vector<Cell> out;
    int nc = int(strips.size());
    check(nc > 1 && 1LL * m * nc < 65536, "bad color count");
    for (int i = 0; i < m; i++) {
      for (auto [e, f, z] : seed) {
        check(z < nc, "bad seed color");
        out.push_back({a.edge(i, e), b.edge(i, f), i * nc + z});
      }
      for (int z = 0; z < nc; z++) {
        for (int e : a.paths[i]) {
          for (int f : b.paths[i])
            out.push_back({e, f, i * nc + z});
          for (int f : strips[z][1])
            out.push_back({e, b.edge(i, f), i * nc + z});
        }
        for (int f : b.paths[i])
          for (int e : strips[z][0])
            out.push_back({a.edge(i, e), f, i * nc + z});
      }
    }
    sort(out.begin(), out.end());
    check(!out.empty() && adjacent_find(out.begin(), out.end()) == out.end(),
          "empty table or duplicate colored cell");
    return out;
  }
};

// Each run of equal (opposite edge, color, nonzero vertex) keys has as
// many distinct alternative edge labels as records. This tests each side
// separately. At vertex zero the two bits can be flipped together.
void moves(const vector<Cell> &v, const Graph &g, int side) {
  vector<u64> keys;
  keys.reserve(2 * v.size());
  for (const auto &t : v)
    for (int x : g.at(t[side]))
      if (x)
        keys.push_back((u64(t[1 - side]) << 32) | (u64(t[2]) << 16) | u64(x));
  sort(keys.begin(), keys.end());
  size_t n = 0;
  for (size_t i = 0, j; i < keys.size(); i = j) {
    for (j = i + 1; j < keys.size() && keys[j] == keys[i]; ++j) {
    }
    check(j - i >= 2, "missing edge move away from zero");
    ++n;
  }
  cout << "Nonzero endpoint tests in graph " << side + 1 << " passed in " << n
       << " fibers\n";
}
void colors(const vector<Cell> &v) {
  map<size_t, size_t> hist;
  for (size_t i = 0, j; i < v.size(); i = j) {
    for (j = i + 1; j < v.size() && v[i][0] == v[j][0] && v[i][1] == v[j][1];
         ++j) {
    }
    check(j - i >= 2, "missing color move");
    ++hist[j - i];
  }
  for (auto [s, n] : hist)
    cout << n << " edge pairs have " << s << " colors\n";
}
vector<Row> expand_rows(const vector<Cell> &v, const Graph &g, const Graph &k) {
  vector<Row> out;
  out.reserve(v.size() * 16);
  for (auto [e, f, z] : v)
    for (int x : g.at(e))
      for (int y : k.at(f))
        for (int i = 0; i < 2; i++)
          for (int j = 0; j < 2; j++) {
            Row row{};
            row[0] = 2 * e + i;
            row[3] = 2 * f + j;
            row[1 + i] = x;
            row[4 + j] = y;
            row[6] = z;
            out.push_back(row);
          }
  return out;
}
// Raw coordinate deletion. A line is represented by its size and the XOR
// of remaining row indices. Once its size is one this gives the last row.
struct Line {
  u32 size = 0, last = 0;
  void add(u32 i) {
    size++;
    last ^= i;
  }
  void remove(u32 i) {
    size--;
    last ^= i;
  }
};
template <int N> struct Table {
  using Word = array<uint16_t, N>;
  vector<Word> words;
  void peel(const string &title) {
    sort(words.begin(), words.end());
    words.erase(unique(words.begin(), words.end()), words.end());
    check(words.size() < numeric_limits<u32>::max() / N, "too many rows");
    u32 n = words.size();
    vector<array<u32, N>> ids(n);
    vector<Line> lines;
    {
      vector<u32> perm(n), scratch(n), count(65536);
      iota(perm.begin(), perm.end(), 0);
      for (int axis = 0; axis < N; axis++) {
        // Stable counting sort on all coordinates other than this one.
        for (int pos = 0; pos < N; pos++)
          if (pos != axis) {
            fill(count.begin(), count.end(), 0);
            for (u32 i : perm)
              count[words[i][pos]]++;
            u32 t = 0;
            for (auto &x : count) {
              u32 a = x;
              x = t;
              t += a;
            }
            for (u32 i : perm)
              scratch[count[words[i][pos]]++] = i;
            perm.swap(scratch);
          }
        Word prev{};
        for (u32 j = 0; j < n; j++) {
          u32 i = perm[j];
          Word key = words[i];
          key[axis] = 0;
          if (!j || prev != key)
            lines.emplace_back();
          ids[i][axis] = lines.size() - 1;
          lines.back().add(i);
          prev = key;
        }
      }
    }
    vector<Word>().swap(words);
    vector<unsigned char> queued(n);
    vector<u32> q;
    auto visit = [&](const Line &l) {
      if (l.size == 1 && !queued[l.last]) {
        q.push_back(l.last);
        queued[l.last] = 1;
      }
    };
    for (const auto &l : lines)
      visit(l);
    unsigned rounds = 0;
    for (size_t head = 0; head < q.size();) {
      ++rounds;
      const size_t stop = q.size();
      for (; head < stop; head++) {
        u32 i = q[head];
        for (u32 j : ids[i]) {
          lines[j].remove(i);
          visit(lines[j]);
        }
      }
    }
    cout << title << "   projected " << n << "   rounds " << rounds
         << "   left " << (n - q.size()) << endl;
    check(q.size() == n, "a pseudocube survived");
  }
};
void exhaustive(const vector<Row> &rows) {
  // 7 choose 4, with inputs in order A X0 X1 B Y0 Y1 Z.
  for (int i = 0; i < 7; i++)
    for (int j = i + 1; j < 7; j++)
      for (int k = j + 1; k < 7; k++)
        for (int l = k + 1; l < 7; l++) {
          Table<4> w;
          w.words.reserve(rows.size());
          for (const auto &r : rows)
            w.words.push_back({r[i], r[j], r[k], r[l]});
          w.peel(to_string(i) + to_string(j) + to_string(k) + to_string(l));
        }
}
void reduced(const vector<Cell> &v, const Graph &g, const Graph &k) {
  // Even with fixed active bits, no aligned tag-slot pair can be part
  // of a pseudocube with either the color or a second tag-slot pair.
  Table<4> w;
  for (size_t j = 0; j < v.size(); j++) {
    auto [e, f, z] = v[j];
    if (j && v[j - 1][0] == e && v[j - 1][1] == f)
      continue;
    for (uint16_t x : g.at(e))
      for (uint16_t y : k.at(f))
        w.words.push_back({uint16_t(e), x, uint16_t(f), y});
  }
  w.peel("e x f y");
  for (int side = 0; side < 2; side++) {
    const auto &graph = side == 0 ? g : k;
    Table<3> c;
    vector<u32> pairs;
    for (auto t : v)
      pairs.push_back(u32(t[side]) << 16 | u32(t[2]));
    sort(pairs.begin(), pairs.end());
    pairs.erase(unique(pairs.begin(), pairs.end()), pairs.end());
    for (auto a : pairs)
      for (uint16_t x : graph.at(a >> 16))
        c.words.push_back({uint16_t(a >> 16), x, uint16_t(a)});
    c.peel(side ? "f y z" : "e x z");
  }
}
int main(int argc, char **argv) {
  try {
    check(argc == 1 || (argc == 2 && string(argv[1]) == "--all"),
          "expected no option or --all");
    Input p;
    Copies a(p.g, p.m, p.parts, 0), b(p.k, p.m, p.parts, 1);
    auto v = p.expand(a, b);
    cout << "Colored cells " << v.size() << "   marginal rows " << 16 * v.size()
         << endl;
    check(v.size() <= (numeric_limits<u32>::max() / 8u),
          "joint count overflow");
    cout << "Joint witness rows " << 64ULL * v.size() * v.size() << endl;
    colors(v);
    moves(v, a.g, 0);
    moves(v, b.g, 1);
    reduced(v, a.g, b.g);
    if (argc == 2)
      exhaustive(expand_rows(v, a.g, b.g));
    cout << "All tests passed\n";
  } catch (const exception &e) {
    cerr << "Verification failed: " << e.what() << '\n';
    return 1;
  }
}
