// An independent check of the upper bounds in uniform_ambiguity.tex.
// Use g++ -O3 -std=c++20 audit_three_draw.cpp. All arithmetic is integral.
// The ordered law uses SEVEN head cells. Finite cases use full simplices
// including all six vertices in the cube case. Recover the mixed quartic
// coefficients by finite differences on sums of vertices.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using I = std::int64_t;
using Wide = __int128_t;
constexpr int H = 7, N = H+2;
using Point = std::array<I, N>;
using Simplex = std::array<Point, N>;

void check(bool valid) {
    if (!valid) throw std::runtime_error("invalid bound or arithmetic range");
}

// For a multiset of up to four vertices, p is their sum, and w contains
// sums of scores at the separate vertices, in units of 1/(3d).
struct Entry {
    Point p{};
    std::array<I, 170> w{};
    Wide value = 0;
};

struct Solver {
    std::string name;
    int a, b, n, dim;
    std::vector<std::string> rows;
    I regular = 0, direct = 0, max_d = 0;
    int max_depth = 0;
    std::vector<Entry> data;
    int index[N+1][N+1][N+1][N+1]{};

    Solver(std::string title, int num, int den,
           std::vector<std::string> finite = {})
        : name(std::move(title)), a(num), b(den),
          n(finite.empty() ? N : int(finite.size())),
          dim(finite.empty() ? n-1 : n), rows(std::move(finite)) {
        // Indices 1,...,n name the vertices. Index zero is padding.
        int next = 0;
        for (int i=0; i<=n; ++i)
          for (int j=0; j<=i; ++j)
            for (int k=0; k<=j; ++k)
              for (int l=0; l<=k; ++l)
                index[i][j][k][l] = next++;
        data.resize(next);
    }

    // Cube missing an edge. In this box the paper treats the true maximum
    // of the polynomial directly. Take rows in the order specified here.
    bool edge_case() const { return name == "missing edge"; }

    bool box(const Point &p, I d) const {
        I y = p[1]+p[3], z = p[2]+p[4];
        return 3*std::min(y,z)>=d && 12*std::max(y,z)<=5*d &&
               32*std::max({std::abs(p[0]-p[5]),std::abs(p[1]-p[3]),
                            std::abs(p[2]-p[4])})<=d;
    }

    int put_scores(Entry &e, I d, bool first) const {
        const auto &p = e.p;
        int pos = 0;
        if (!rows.empty()) {
            int m = int(rows[0].size());
            Point means{};
            for (int i=0; i<n; ++i)
              for (int c=0; c<m; ++c)
                means[c] += 3*p[i]*(rows[i][c]-'0');
            for (int i=0; i<n; ++i)
              for (int j=0; j<=i; ++j)
                for (int k=0; k<=j; ++k) {
                    I score = 0;
                    for (int c=0; c<m; ++c) {
                        int z = rows[i][c]+rows[j][c]+rows[k][c]-3*'0';
                        score = std::max(score, std::abs(d*z-means[c]));
                    }
                    e.w[pos++] = score;
                }
        } else {
            // Include the trial tail mass as an extra coordinate whenever
            // there is at most one hit outside the head.
            for (int i=0; i<=H; ++i)
              for (int j=0; j<=std::min(H-1,i); ++j)
                for (int k=0; k<=j; ++k) {
                    I score = 0;
                    for (int c=0; c<=H; ++c) {
                        int z = (i==c)+(j==c)+(k==c);
                        score = std::max(score, std::abs(d*z-3*p[c]));
                    }
                    e.w[pos++] = score;
                }
            for (int i=0; i<H; ++i) {
                I head = 0;
                for (int c=0; c<H; ++c)
                    head = std::max(head, std::abs(d*(i==c)-3*p[c]));
                e.w[pos++] = std::max(head,d);
                e.w[pos++] = std::max(head,2*d-3*p[H]);
            }
            e.w[pos++] = std::max(3*p[0],d);
            e.w[pos++] = first ? d-3*p[H] : std::max(I(0),2*d-3*p[0]-3*p[H]);
            e.w[pos++] = 3*(d-p[H]);
        }
        check(pos <= int(e.w.size()));
        return pos;
    }

    Wide evaluate(const Entry &e) const {
        const auto &p = e.p;
        const auto &w = e.w;
        Wide val = 0;
        int q = 0, count = rows.empty() ? H : n;
        for (int i=0; i<count; ++i)
          for (int j=0; j<=i; ++j)
            for (int k=0; k<=j; ++k) {
                int mult = i==k ? 1 : (i==j || j==k ? 3 : 6);
                val += Wide(mult)*p[i]*p[j]*p[k]*w[q++];
            }
        if (!rows.empty()) return val;
        const I v = p[H], t = p[H+1];
        for (int i=0; i<H; ++i)
          for (int j=0; j<=i; ++j)
            val += Wide(i==j ? 3 : 6)*t*p[i]*p[j]*w[q++];
        for (int i=0; i<H; ++i) {
            I different = w[q++], same = w[q++];
            val += Wide(3)*t*p[i]*(t*different + v*(same-different));
        }
        I base = w[q++], pair = w[q++], all = w[q++];
        val += Wide(t)*t*t*base + Wide(3)*t*v*(t-v)*pair
               + Wide(t)*v*v*(all-base);
        return val;
    }

    void recurse(Simplex &s, I d, int depth) {
        // Each coordinate in a sum is at most 4d. Each score is at most
        // 12d. Each cubic group integrates probabilities of total at
        // most (4d)^3, except the three-tail group where a factor 3
        // suffices. Thus |evaluate| <= 12*(4d)^4. Even 15 terms times
        // b<=100000 fit below 2^127. Inner quadratic products fit in int64.
        check(d > 0 && d <= (I(1)<<23) && b<=100000 && depth<=100);
        max_depth = std::max(max_depth,depth);
        max_d = std::max(max_d,d);
        bool interior = rows.empty();
        I center = 0;
        for (int i=0; i<n; ++i) {
            center += s[i][0];
            interior &= (3*(s[i][0]-s[i][1])>=d && 3*(s[i][0]+s[i][1])<=2*d);
        }
        if (edge_case()) {
            interior = true;
            for (int i=0; i<n; ++i) interior &= box(s[i],d);
        }
        if (interior) { ++direct; return; }
        // Choose one of the two convex envelopes for this whole simplex.
        int width = 0;
        for (int i=1; i<=n; ++i) {
            Entry &u = data[index[i][0][0][0]];
            u.p = s[i-1];
            width = put_scores(u,d,3*center<=d*n);
            u.value = evaluate(u);
        }
        Wide worst = 0;
        std::array<int,4> bad{};
        for (int i=1; i<=n; ++i)
          for (int j=1; j<=i; ++j)
            for (int k=0; k<=j; ++k)
              for (int l=0; l<=k; ++l) {
                const Entry &x = data[index[i][0][0][0]];
                const Entry &y = data[index[j][k][l][0]];
                Entry &u = data[index[i][j][k][l]];
                for (int r=0; r<n; ++r) u.p[r] = x.p[r]+y.p[r];
                for (int r=0; r<width; ++r) u.w[r] = x.w[r]+y.w[r];
                u.value = evaluate(u);
                if (l==0) continue;
                // The fourth difference retains just the terms in
                // which all four arguments occur, even at repetitions.
                auto f = [&](int r,int z=0,int v=0) -> Wide {
                    return data[index[r][z][v][0]].value;
                };
                Wide mixed = u.value
                   -f(j,k,l)-f(i,k,l)-f(i,j,l)-f(i,j,k)
                   +f(i,j)+f(i,k)+f(i,l)+f(j,k)+f(j,l)+f(k,l)
                   -f(i)-f(j)-f(k)-f(l);
                check(mixed>=0);
                if (mixed>worst) {
                    worst = mixed;
                    bad = {i-1,j-1,k-1,l-1};
                }
              }
        if (b*worst <= Wide(72)*a*d*d*d*d) { ++regular; return; }

        I distance = 0;
        int one = -1, two = -1;
        // A monomial supported entirely in the box need not pass the
        // small outer bound. Then force a split involving the other points.
        std::array<int,4+N> candidates{};
        std::copy(bad.begin(),bad.end(),candidates.begin());
        int count = 4;
        if (edge_case() && std::all_of(bad.begin(),bad.end(),
                [&](int i) { return box(s[i],d); })) {
            for (int j=0; j<n; ++j) if (!box(s[j],d)) candidates[count++]=j;
        }
        for (int i=0; i<count; ++i) for (int j=0; j<count; ++j) {
            int r=candidates[i], z=candidates[j];
            if (r>=z) continue;
            I q = 0;
            for (int j=0; j<dim; ++j) {
                I diff = s[r][j]-s[z][j];
                q += diff*diff;
            }
            if (q>distance) {
                distance = q;
                one=r; two=z;
            }
        }
        check(distance>0);
        Simplex next = s;
        bool odd = false;
        for (int r=0; r<n; ++r) odd |= (s[one][r]+s[two][r])%2;
        if (odd) for (Point &p:next) for (I &z:p) z*=2;
        Point mid{};
        for (int r=0; r<n; ++r) mid[r]=(next[one][r]+next[two][r])/2;
        for (int r:{one,two}) {
            std::swap(next[r],mid);
            recurse(next,d*(odd?2:1),depth+1);
            std::swap(next[r],mid);
        }
    }

    void run() {
        if (edge_case()) {
            check((rows == std::vector<std::string>{"100","010","001","110","101","000"}));
        }
        Simplex root{};
        I d = rows.empty()?840:1;
        if (rows.empty()) {
            for (int i=0; i<n; ++i) {
                for (int j=0; j<i; ++j) root[i][j]=d/i;
                root[i][H+1] = i==0?d:i>H?d/i:0;
            }
        } else {
            for (int i=0; i<n; ++i) root[i][i]=d;
        }
        recurse(root,d,0);
        std::cout << name << (edge_case() ? " outside box <= " : " <= ") << a << "/" << b << ", " << regular
                  << " polynomial leaves, " << direct << " analytic leaves, depth "
                  << max_depth << ", largest denominator " << max_d << std::endl;
    }
};

int main() {
    Solver("two cells and blank",8,25,{"10","01","00"}).run();
    Solver("three cells and blank",7,20,{"100","010","001","000"}).run();
    Solver("square",1,3,{"00","10","01","11"}).run();
    Solver("five rows",187,500,{"000","010","100","001","011"}).run();
    Solver("six rows",187,500,{"001","010","100","110","101","011"}).run();
    Solver("seven head cells and unrestricted tail",3,8).run();
    Solver("five rows, refined",9331,25000,{"000","010","100","001","011"}).run();
    Solver("six rows, refined",9331,25000,{"001","010","100","110","101","011"}).run();
    Solver("missing edge",1507,4000,{"100","010","001","110","101","000"}).run();
}
