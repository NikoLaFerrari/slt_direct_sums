// Two parameter axes and a fixed triple of active ternary inputs.
// Each occupied tag edge carries a 3-pseudocube. On triples with no
// reference symbol every word can also change either tag. Test DS<=3.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
#include <utility>
#include <set>
#include <numeric>
#include <string>
using namespace std;
using M = uint32_t;
using I = array<int, 3>;
constexpr M one(int i) { return M(1) << i; }
constexpr M full = one(27) - 1;
bool use_symmetry = true;
int value(int w, int d) { return (w / (d == 0 ? 1 : d == 1 ? 3 : 9)) % 3; }
M dirs[3], key[27];
void init() {
    for (int i = 0; i < 27; i++) {
        for (int j = 0; j < 3; j++)
            if (!value(i, j))
                dirs[j] |= one(i);
        for (int b = 0; b < 8; b++) {
            bool ok = true;
            for (int j = 0; j < 3; j++)
                if (value(i, j) != 2 && value(i, j) != ((b >> j) & 1))
                    ok = false;
            if (ok)
                key[i] |= one(b);
        }
    }
}
// Dimension of the even subspace supported on the mask.
// The 8 free coefficients are values away from the three reference planes.
int dim(M m) {
    M basis[8] = {};
    int d = 8;
    for (M s = full ^ m; s; s &= s - 1) {
        M x = key[countr_zero(s)];
        while (x) {
            int i = countr_zero(x);
            if (basis[i])
                x ^= basis[i];
            else {
                basis[i] = x;
                d--;
                break;
            }
        }
        if (!d)
            return 0;
    }
    return d;
}
int pos(M m) {
    int h = 0;
    for (int i = 0; i < 8; i++) {
        int w = (i & 1) + 3 * ((i >> 1) & 1) + 9 * (i >> 2);
        if (m & one(w))
            h |= one(i);
    }
    return h;
}
M strip(M m, int k) {
    const int d = k == 0 ? 1 : k == 1 ? 3 : 9;
    M a = m & dirs[k], b = (m >> d) & dirs[k], c = (m >> (2 * d)) & dirs[k];
    return (a & (b | c)) | ((b & (a | c)) << d) | ((c & (a | b)) << (2 * d));
}
M peel(M m, int n = 3) {
    for (;;) {
        M before = m;
        for (int j = 0; j < n; j++)
            m = strip(m, j);
        if (!m || before == m)
            return m;
    }
}
struct Block {
    M m;
    int h, d;
    array<M, 3> sh = {};
    Block(M x) : m(x), h(pos(x)), d(dim(x)) {
        for (int j = 0; j < 3; j++) {
            for (M t = m; t; t &= t - 1) {
                int i = countr_zero(t);
                sh[j] |= one(value(i, (j + 1) % 3) + 3 * value(i, (j + 2) % 3));
            }
        }
    }
};
int dim2(M a) {
    int n = 0;
    for (M i = 1; i < 512; i++) {
        if (i & ~a)
            continue;
        if ((i ^ (i >> 3) ^ (i >> 6)) & 7)
            continue;
        if ((i ^ (i >> 1) ^ (i >> 2)) & 73)
            continue;
        n++;
    }
    return bit_width(unsigned(n));
}
int rank2[512];
M core2[512];
vector<Block> P;
vector<int> by[256], singles;
vector<array<int, 2>> pairs2;
vector<vector<int>> next2;

vector<vector<int>> action;
bool canonical(const vector<int> &ids) {
    if (!use_symmetry)
        return true;
    for (auto &p : action) {
        for (int i : ids)
            if (p[i] != i) {
                if (p[i] < i)
                    return false;
                break;
            }
    }
    return true;
}
// Reduce each edge layer by inclusion while preserving exactly its
// set of triples avoiding the reference symbol 2. This keeps both tag
// moves at those triples and can only decrease the dimension.
void make_blocks() {
    vector<M> layers;
    for (M i = 0; i < 512; i++) {
        if (peel(i, 2) == i)
            layers.push_back(i);
        rank2[i] = dim2(i);
        core2[i] = peel(i, 2);
    }
    vector<M> whole;
    for (M x : layers)
        for (M y : layers)
            for (M z : layers) {
                M m = x | (y << 9) | (z << 18);
                if (m && peel(m) == m)
                    whole.push_back(m);
            }
    assert(whole.size() == 21739);
    sort(whole.begin(), whole.end(),
         [](M a, M b) { return make_pair(popcount(a), a) < make_pair(popcount(b), b); });
    for (M m : whole) {
        int h = pos(m);
        assert(h && dim(m));
        bool skip = false;
        for (int i : by[h])
            if ((P[i].m & m) == P[i].m) {
                skip = true;
                break;
            }
        if (skip)
            continue;
        by[h].push_back(P.size());
        if (dim(m) == 1)
            singles.push_back(P.size());
        P.emplace_back(m);
    }
    cout << "Nonempty ternary pseudocubes " << whole.size() << ", high-mask-minimal " << P.size()
         << ", dimension one " << singles.size() << endl;
    I perm = {0, 1, 2};
    map<M, int> ids;
    for (int i = 0; i < int(P.size()); i++)
        ids[P[i].m] = i;
    do {
        for (int signs = 0; signs < 8; signs++) {
            array<int, 27> trans = {};
            for (int i = 0; i < 27; i++) {
                int idx = 0;
                for (int j = 2; j >= 0; j--) {
                    int a = value(i, perm[j]);
                    if (a != 2)
                        a ^= (signs >> j) & 1;
                    idx = idx * 3 + a;
                }
                trans[i] = idx;
            }
            vector<int> p;
            for (auto &x : P) {
                M m = 0;
                for (M t = x.m; t; t &= t - 1)
                    m |= one(trans[countr_zero(t)]);
                p.push_back(ids.at(m));
            }
            action.push_back(p);
        }
    } while (next_permutation(perm.begin(), perm.end()));
    // At a tag vertex of degree two, the layers have the same set of
    // nonreference triples. They cannot share an even vector. Count their
    // joint rank on three inputs and the ranks of their common pair graphs.
    int low = 100, common = 0, n = 0;
    next2.resize(P.size());
    for (int h = 1; h < 256; h++) {
        array<M, 3> meet = {511, 511, 511};
        for (int a : by[h]) {
            auto &x = P[a];
            for (int j = 0; j < 3; j++)
                meet[j] &= x.sh[j];
            for (int b : by[h]) {
                auto &y = P[b];
                if (dim(x.m & y.m))
                    continue;
                int d = dim(x.m | y.m), c = 0;
                for (int j = 0; j < 3; j++)
                    c += rank2[x.sh[j] & y.sh[j]];
                low = min(low, d + c);
                n++;
                if (d == 2)
                    pairs2.push_back({a, b});
                if (d <= 3)
                    next2[a].push_back(b);
            }
        }
        if (rank2[meet[0]] || rank2[meet[1]] || rank2[meet[2]])
            common++;
    }
    cout << "Common projected cycle: " << common
         << " of 255 nonzero masks. Ordered degree-two pairs " << n << ", min combined cost " << low
         << ", at cost two on triple " << pairs2.size() << endl;
    assert(common == 255 && low >= 7);
}
// Exact peeling on one tag and three ordinary inputs. Alternate
// peeling each ordinary slice with removing all tag singletons.
bool has_cube(array<M, 4> v, int n) {
    while (true) {
        M pm = 0, repeat = 0;
        bool changed = false;
        for (int i = 0; i < n; i++) {
            M c = peel(v[i]);
            if (c != v[i])
                changed = true;
            v[i] = c;
            repeat |= pm & c;
            pm |= c;
        }
        if (!repeat)
            return false;
        if (!changed && repeat == pm)
            return true;
        for (int i = 0; i < n; i++)
            v[i] &= repeat;
    }
}
struct State {
    // a and b are tag coordinates. Vacant entries have mask zero.
    int n, m;
    array<M, 4> A = {}, B = {};

    int u[8], v[8], p[8], k = 0;
    State(int n, int m) : n(n), m(m) {}
    void add(int i, int j, int id) {
        assert(k < 8);
        u[k] = i;
        v[k] = j;
        p[k++] = id;
        A[i] |= P[id].m;
        B[j] |= P[id].m;
    }
    // Exact peeling on both tags and the ordinary pair omitting j.
    // In each pass peel the pair within each edge layer. On each end
    // of a tag edge keep only pairs also seen on a different incident edge.
    bool shadow(int j) const {
        M s[8] = {};
        for (int l = 0; l < k; l++)
            s[l] = P[p[l]].sh[j];
        for (;;) {
            M ma[4] = {}, mb[4] = {}, ra[4] = {}, rb[4] = {};
            bool changed = false, alive = false;
            for (int l = 0; l < k; l++) {
                M z = core2[s[l]];
                if (z != s[l])
                    changed = true;
                s[l] = z;
                int x = u[l], y = v[l];
                ra[x] |= ma[x] & z;
                ma[x] |= z;
                rb[y] |= mb[y] & z;
                mb[y] |= z;
            }
            for (int l = 0; l < k; l++) {
                M z = s[l] & ra[u[l]] & rb[v[l]];
                if (z != s[l])
                    changed = true;
                s[l] = z;
                if (z)
                    alive = true;
            }
            if (!alive || !changed)
                return alive;
        }
    }
    bool valid(int left) const {
        // A future edge may already be included in the union of the
        // incident layers. Charge rank of that union once, independently
        // checking the sum of ranks of the individual edge layers.
        int ca = 0, cb = 0, d = left;
        for (int i = 0; i < n; i++)
            ca += dim(A[i]);
        for (int i = 0; i < m; i++)
            cb += dim(B[i]);
        for (int i = 0; i < k; i++)
            d += P[p[i]].d;
        if (ca > 8 || cb > 8 || d > 8)
            return false;
        if (has_cube(A, n) || has_cube(B, m))
            return false;
        for (int j = 0; j < 3; j++)
            if (shadow(j))
                return false;
        return true;
    }

    bool check() const {
        for (int l = 0; l < k; l++) {
            int a = 0, b = 0;
            for (int t = 0; t < k; t++)
                if (l != t) {
                    if (u[l] == u[t])
                        a |= P[p[t]].h;
                    if (v[l] == v[t])
                        b |= P[p[t]].h;
                }
            if (P[p[l]].h & ~(a & b))
                return false;
        }
        return valid(0);
    }
    void found() const {
        cout << "Survivor!" << endl;
        for (int l = 0; l < k; l++)
            cout << u[l] << ' ' << v[l] << ' ' << P[p[l]].m << endl;
        exit(1);
    }
};
int64_t nodes[10] = {};
// Up to relabeling, the four degree-two columns have row pairs
// 01,01,02,02 or 01,01,02,12. Each column has rank exactly two:
// the four ranks are at least two apiece and sum to at most eight.
void k34(State s, int i, int type) {
    if (i == 4) {
        if (s.check())
            s.found();
        return;
    }
    int l = i == 3 && type ? 1 : 0, r = i < 2 ? 1 : 2;
    for (auto [a, b] : pairs2) {
        if (i == 0 && !canonical({a, b}))
            continue;
        State z = s;
        z.add(l, i, a);
        z.add(r, i, b);
        if (!z.valid(6 - 2 * i))
            continue;
        nodes[i]++;
        k34(z, i + 1, type);
    }
}
// The seven-edge graph has two length-three paths between its
// degree-three vertices and a direct edge. Each internal degree-two
// vertex can consume at most three dimensions, because the other two
// vertices on its side cost at least two and three, respectively.
void paths33() {
    vector<I> path, first;
    for (int b = 0; b < int(P.size()); b++)
        for (int a : next2[b])
            for (int c : next2[b]) {
                if (a == c || dim(P[a].m & (P[b].m | P[c].m)) || dim(P[c].m & (P[b].m | P[a].m)))
                    continue;
                auto r = State(3, 3);
                r.add(0, 1, a);
                r.add(1, 1, b);
                r.add(1, 0, c);
                if (!r.valid(4))
                    continue;
                path.push_back({a, b, c});
                if (canonical({a, b, c}))
                    first.push_back({a, b, c});
            }
    cout << "Two long paths: " << path.size() << " candidates, " << first.size()
         << " choices for first" << endl;
    uint64_t after = 0, end = 0;
    for (auto [a, b, c] : first) {
        State s(3, 3);
        s.add(0, 1, a);
        s.add(1, 1, b);
        s.add(1, 0, c);
        for (auto [d, e, f] : path) {
            State r = s;
            r.add(0, 2, d);
            r.add(2, 2, e);
            r.add(2, 0, f);
            if (!r.valid(1))
                continue;
            after++;
            int h = P[a].h, k = P[d].h;
            for (int mask = h & k;; mask = (mask - 1) & h & k) {
                for (int x : by[(h ^ k) | mask]) {
                    State q = r;
                    q.add(0, 0, x);
                    if (q.check())
                        q.found();
                    end++;
                }
                if (!mask)
                    break;
            }
        }
    }
    cout << "K33 minus matching of size two, compatible paths " << after << ", center tests " << end
         << endl;
}

// The eight-edge 3 by 3 graph has its (2,2) edge absent.
// Every individual layer costs one. At any vertex the union costs
// exactly its degree, by summing on that side. For one of its outer
// edges x, t[x][a] lists the completions b of a degree-three vertex.
// The nonreference mask of b must lie between the symmetric
// difference and union of the masks of x and a.
void missing33() {
    int N = P.size();
    vector<bool> endpoint(N);
    for (auto [x, y] : pairs2)
        endpoint[x] = endpoint[y] = true;
    vector<vector<vector<int>>> t(N);
    uint64_t total = 0;
    for (int x = 0; x < N; x++)
        if (endpoint[x]) {
            t[x].resize(N);
            for (int a : singles) {
                int h = P[x].h, k = P[a].h;
                if (dim(P[x].m & P[a].m) || dim(P[x].m | P[a].m) > 3)
                    continue;
                for (int mask = h & k;; mask = (mask - 1) & h & k) {
                    for (int b : by[(h ^ k) | mask]) {
                        if (P[b].d != 1 || dim(P[x].m & P[b].m) || dim(P[a].m & P[b].m))
                            continue;
                        if (dim(P[x].m | P[a].m | P[b].m) != 3)
                            continue;
                        if (has_cube({P[x].m, P[a].m, P[b].m, 0}, 3))
                            continue;
                        t[x][a].push_back(b);
                        total++;
                    }
                    if (!mask)
                        break;
                }
            }
        }
    cout << "K33 minus an edge, " << total << " admissible ordered degree-three completions"
         << endl;
    uint64_t cross = 0, inner = 0, full = 0;
    for (auto [x, y] : pairs2) {
        if (!canonical({x, y}))
            continue;
        State s(3, 3);
        s.add(0, 2, x);
        s.add(1, 2, y);
        for (auto [z, w] : pairs2) {
            State r = s;
            r.add(2, 0, z);
            r.add(2, 1, w);
            if (!r.valid(4))
                continue;
            cross++;
            for (int a : singles) {
                if (t[x][a].empty() || t[z][a].empty())
                    continue;
                for (int b : t[x][a])
                    for (int c : t[z][a]) {
                        inner++;
                        if (t[y][c].empty() || t[w][b].empty())
                            continue;
                        for (int d : t[y][c])
                            if (find(t[w][b].begin(), t[w][b].end(), d) != t[w][b].end()) {
                                State q = r;
                                q.add(0, 0, a);
                                q.add(0, 1, b);
                                q.add(1, 0, c);
                                q.add(1, 1, d);
                                full++;
                                if (q.check())
                                    q.found();
                            }
                    }
            }
        }
    }
    cout << "K33 minus an edge, " << cross << " peripheral crosses, " << inner << " partial, "
         << full << " complete tests" << endl;
}
int main(int argc, char **argv) {
    init();
    make_blocks();
    if (argc == 2 && string(argv[1]) == "--no-symmetry")
        use_symmetry = false;
    else if (argc != 1) {
        cerr << "usage: check_two_tags [--no-symmetry]" << endl;
        return 2;
    }
    paths33();
    missing33();
    for (int mode = 0; mode < 2; mode++) {
        fill(nodes, nodes + 10, 0);
        k34(State(3, 4), 0, mode);
        cout << "Subgraph of K34, type " << mode << ": ";
        for (int i = 0; i < 4; i++)
            cout << nodes[i] << ' ';
        cout << endl;
    }
    cout << "No surviving two-tag trace." << endl;
    return 0;
}
