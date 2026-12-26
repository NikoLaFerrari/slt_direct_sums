// Final case of the five-bit theorem with two arbitrary ternary tags.
// Each tag must now have exactly three labels, each costing >=3 triples.
// This check uses the local exclusions in five_bit_ternary.py.
#include "five_bit_cube.hpp"
#include <map>
#include <unordered_map>

using Axis = array<Mask, 3>;
using Family = map<Mask, vector<Axis>>;
using Move = array<int, 32>;
const Cube cube;

// These lists are the cost-three part of SURVIVORS and LIGHT, respectively.
constexpr Mask small[] = {16381,    16383,    1013631,  2047807,  2062207,
                          2079679,  4153151,  18856895, 19887999, 20949949,
                          20949951, 20950959, 28036603, 28036607, 28037103,
                          28048811, 28049291, 28049323};
constexpr Mask light[] = {16383, 1013631};

Mask image(Mask s, const Move &f) {
  Mask t = 0;
  for (; s; s &= s - 1)
    t |= bit(f[countr_zero(s)]);
  return t;
}

// Only the intersection with s matters for the set of shared words.
bool possible(Mask s, Mask shared) {
  static unordered_map<uint64_t, bool> cache;
  uint64_t key = (uint64_t(s) << 32) | (s & shared);
  auto [pos, added] = cache.try_emplace(key);
  if (added)
    pos->second = cube.possible(s, shared);
  return pos->second;
}

Family single_axes(const array<set<Mask>, 5> &shapes) {
  vector<pair<Mask, Mask>> second;
  vector<vector<Mask>> third(1024);
  // For a fixed cost-three pair the first two labels spend six
  // distinct triples. List third labels disjoint from each such set.
  auto add = [&](Mask rep, bool cost_three) {
    for (Mask z : cube.orbit(rep)) {
      Mask used = cube.shattered(z, 3);
      if (cost_three)
        second.emplace_back(z, used);
      Mask free = (~used) & 1023;
      for (Mask p = free; p; p = (p - 1) & free)
        if (popcount(p) == 6)
          third[p].push_back(z);
    }
  };
  for (Mask x : small) {
    assert(shapes[3].contains(x));
    add(x, true);
  }
  for (Mask x : shapes[4])
    add(x, false);
  Family axes;
  long long tested = 0, passed = 0;
  for (Mask x : light) {
    Mask tx = cube.shattered(x, 3);
    Mask dx = x ^ cube.degree(x, 3);
    for (auto [y, ty] : second) {
      if ((tx & ty) || cube.shattered(x | y, 4))
        continue;
      Mask dy = y ^ cube.degree(y, 3);
      for (Mask z : third[tx | ty]) {
        ++tested;
        if ((dx & ~(y | z)) || (dy & ~(x | z)))
          continue;
        if ((z ^ cube.degree(z, 3)) & ~(x | y))
          continue;
        Mask u = x | y | z;
        if (cube.shattered(u, 4) || cube.degree(u, 3) != u)
          continue;
        if (!possible(x, y | z) || !possible(y, x | z) || !possible(z, x | y))
          continue;
        axes[u].push_back({x, y, z});
        ++passed;
      }
    }
  }
  cout << "Single axes: " << tested << " tested, " << passed << " admitted\n";
  assert(tested == 230516608 && passed == 210370);
  return axes;
}

Family normalize(const Family &axes) {
  Family result;
  for (auto &[u, list] : axes) {
    Mask key = cube.orbit(u).front();
    auto &out = result[key];
    // Keep every placement over the normalized union. Normalizing
    // each tag independently would lose relative orientations.
    for (auto &f : cube.moves) {
      if (image(u, f) != key)
        continue;
      for (auto &s : list) {
        Axis v = {image(s[0], f), image(s[1], f), image(s[2], f)};
        sort(v.begin(), v.end());
        out.push_back(v);
      }
    }
  }
  long long n = 0;
  for (auto &[k, a] : result) {
    sort(a.begin(), a.end());
    a.erase(unique(a.begin(), a.end()), a.end());
    n += a.size();
  }
  cout << "Common unions: " << result.size()
       << ", normalized tag descriptions: " << n << '\n';
  assert(result.size() == 33 && n == 90000);
  return result;
}

struct State {
  Axis u;
  Mask single, at_most_two = 0, at_most_three = 0, at_most_four = 0;
  explicit State(Axis a) : u(a) {
    single =
        (a[0] | a[1] | a[2]) & ~((a[0] & a[1]) | (a[1] & a[2]) | (a[0] & a[2]));
    for (Mask layer : u)
      for (Mask s = layer; s; s &= s - 1) {
        int w = countr_zero(s), d = popcount(cube.adjacent[w] & layer);
        if (d <= 2)
          at_most_two |= bit(w);
        if (d <= 3)
          at_most_three |= bit(w);
        if (d <= 4)
          at_most_four |= bit(w);
      }
  }
};

// The word has too few bit moves in at least one of its label sets.
// A word with one label on k different tags needs 2+k bit moves there.
bool incompatible(const State &a, const State &b) {
  return (a.single & b.at_most_two) || (b.single & a.at_most_two) ||
         (a.single & b.single & (a.at_most_three | b.at_most_three));
}

// At a cell of a grid on r tags, compute the words with at least r+2
// moves inside the grid. Each absent tag can supply at most one move.
template <int r> Mask allowed(Mask s, const array<Mask, r> &tag_neighbors) {
  Mask counts[r + 3] = {~Mask(0)};
  auto increment = [&](Mask n) {
    for (int t = r + 2; t >= 1; t--)
      counts[t] |= counts[t - 1] & n;
  };
  for (int j = 0; j < 5; j++) {
    Mask z = cube.zeros[j];
    increment(((s & z) << (1 << j)) | ((s & ~z) >> (1 << j)));
  }
  for (Mask n : tag_neighbors)
    increment(n);
  return s & counts[r + 2];
}

bool pair_survives(const State &a, const State &b) {
  Mask cells[3][3];
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++)
      cells[i][j] = a.u[i] & b.u[j];
  for (;;) {
    Axis x{}, y{};
    bool changed = false;
    for (int i = 0; i < 3; i++)
      for (int j = 0; j < 3; j++) {
        Mask &s = cells[i][j];
        Mask t = allowed<2>(s, {cells[(i + 1) % 3][j] | cells[(i + 2) % 3][j],
                                cells[i][(j + 1) % 3] | cells[i][(j + 2) % 3]});
        if (t != s)
          changed = true;
        s = t;
        x[i] |= s;
        y[j] |= s;
      }
    if (x != a.u || y != b.u)
      return false;
    if (!changed)
      return true;
  }
}

int triple_test(const State &a, const State &b, const State &c) {
  Mask twice =
      (a.single & b.single) | (a.single & c.single) | (b.single & c.single);
  Mask thrice = a.single & b.single & c.single;
  if ((twice & (a.at_most_three | b.at_most_three | c.at_most_three)) ||
      (thrice & (a.at_most_four | b.at_most_four | c.at_most_four)))
    return 0;
  Mask cells[3][3][3];
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++)
      for (int k = 0; k < 3; k++)
        cells[i][j][k] = a.u[i] & b.u[j] & c.u[k];
  for (;;) {
    Axis x{}, y{}, z{};
    bool changed = false;
    for (int i = 0; i < 3; i++)
      for (int j = 0; j < 3; j++)
        for (int k = 0; k < 3; k++) {
          Mask &s = cells[i][j][k];
          Mask t = allowed<3>(
              s, {cells[(i + 1) % 3][j][k] | cells[(i + 2) % 3][j][k],
                  cells[i][(j + 1) % 3][k] | cells[i][(j + 2) % 3][k],
                  cells[i][j][(k + 1) % 3] | cells[i][j][(k + 2) % 3]});
          if (t != s)
            changed = true;
          s = t;
          x[i] |= s;
          y[j] |= s;
          z[k] |= s;
        }
    if (x != a.u || y != b.u || z != c.u)
      return 1;
    if (!changed)
      return 2;
  }
}

int main() {
  auto shapes = cube.enumerate();
  Family all = normalize(single_axes(shapes));
  long long partial = 0, pairs = 0;
  array<long long, 3> outcome{};
  for (auto &[key, axes] : all) {
    vector<State> states;
    for (auto &a : axes)
      states.emplace_back(a);
    int n = int(states.size());
    vector<vector<int>> adj(n);
    // Include equality throughout. Two tags may have the same description.
    for (int i = 0; i < n; i++)
      for (int j = 0; j <= i; j++) {
        if (incompatible(states[i], states[j]))
          continue;
        ++partial;
        if (pair_survives(states[i], states[j])) {
          ++pairs;
          adj[i].push_back(j);
        }
      }
    for (int i = 0; i < n; i++)
      for (int j : adj[i])
        for (int k : adj[j]) {
          if (binary_search(adj[i].begin(), adj[i].end(), k))
            ++outcome[triple_test(states[i], states[j], states[k])];
        }
  }
  cout << "Pairs passing private-word test: " << partial
       << ", passing peeling: " << pairs << '\n';
  cout << "Triples excluded by private words: " << outcome[0]
       << ", excluded by peeling: " << outcome[1] << ", left: " << outcome[2]
       << '\n';
  assert(partial == 421018 && pairs == 910);
  assert(outcome[0] == 1031 && outcome[1] == 6 && !outcome[2]);
}
