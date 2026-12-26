// Positive-triple assignment with parity completion.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using u = uint64_t;
const int Q = 4, M = 8, E = M * M;
constexpr int sq = Q * Q;
constexpr int cub = Q * Q * Q;
constexpr u bit(int i) { return u(1) << i; }
struct Fitness {
  double val;
  int ok, used, ne, faults;
  int before[5], after[5];
  void print() {
    cerr << " score " << fixed << setprecision(4) << val << " free " << ok
         << " t/e " << used << "/" << ne;
    for (int i = 0; i < 5; i++)
      cerr << " " << after[i] << "/" << before[i];
  }
};
mt19937 rng;
int randn(int n) { return (uint64_t(rng()) * n) >> 32; }
int a,b,da[M],db[M];u allowed=0,mask0=0;int option=0;
int nn;
u corners[cub];
int ids[cub];
u prmask[3][Q];
int steps[] = {sq, Q, 1};
int pos[3][cub];
using Config = array<u, cub>;
u extract(u p, int i) {
  u r = 0;
  while (p) {
    int j = countr_zero(p);
    p &= p - 1;
    r |= bit(pos[i][j]);
  }
  return r;
}
// Bit-parallel singleton deletion along two or three ordinary axes.
// For each line, v contains its first bit exactly when at least two
// of the four possible values occur.
template <int ord> u peelordinary(u mask) {
  u t = mask;
  for (int i = 3 - ord; i < 3; i++) {
    auto s = steps[i];
    u v0 = mask & prmask[i][0], v1 = (mask >> s) & prmask[i][0],
      v2 = (mask >> (2 * s)) & prmask[i][0],
      v3 = (mask >> (3 * s)) & prmask[i][0];
    u v = ((v0 | v1) & (v2 | v3)) | (v0 & v1) | (v2 & v3);
    v |= v << s;
    v |= v << (2 * s);
    t &= v;
  }
  return t;
}
inline void strip(u *t, int n, int s) {
  u seen = 0, twice = 0;
  for (int k = 0; k < n * s; k += s) {
    twice |= seen & t[k];
    seen |= t[k];
  }
  for (int k = 0; k < n * s; k += s)
    t[k] &= twice;
}
int countall(const u *x, int n) {
  int ret = 0;
  for (int i = 0; i < n; i++)
    ret += popcount(x[i]);
  return ret;
}
template <int ord> void process(u *x, int m, int n, Fitness &h, int i) {
  int N = m * n;
  int before = h.before[i] = countall(x, N), last = before;
  while (last) {
    for (int j = 0; j < m; j++)
      strip(x + j * n, n, 1);
    if (m > 1)
      for (int j = 0; j < n; j++)
        strip(x + j, m, n);
    for (int j = 0; j < N; j++)
      x[j] = peelordinary<ord>(x[j]);
    int r = countall(x, N);
    if (r == last)
      break;
    last = r;
  }
  h.after[i] = last;
  if (!last)
    h.ok++;
  else
    h.val += 0.7 + double(last) / before;
}
// Evaluate a random assignment of tag graphs to the 27 positive triples.
// Each box contributes eight bits by XOR. Penalize surviving cores on
// each four-input projection, with a bias against very few positive words.

int violation(u*t,int m,int h,int pos){
 u seen=0,twice=0;
 for(int k=0;k<m*h;k+=h){twice|=seen&t[k];seen|=t[k];}
 return popcount(seen&~twice&~prmask[pos][0]);
}
void erase(u*x,int n,int s,u extra){
 u seen=0,twice=0;
 for(int k=0;k<n*s;k+=s){twice|=seen&x[k];seen|=x[k];}
 for(int k=0;k<n*s;k+=s)x[k]&=twice|extra;
}
bool rw(int ord,u *x,int n,Fitness&h,int i){
 int start=h.before[i]=countall(x,n),last=start;
 int t=i-2;
 while(last){
  if(ord==3)erase(x,n,1, (option&1)?0:mask0);
  else{
   for(int j=0;j<a;j++)if(da[j]!=t||(option&2))erase(x+j*b,b,1,0);
   for(int j=0;j<b;j++)if(db[j]!=t||(option&2))erase(x+j,a,b,0);
  }
  for(int j=0;j<n;j++)if(x[j])x[j]=ord==3?peelordinary<3>(x[j]):peelordinary<2>(x[j]);
  int r=countall(x,n);if(r==last)break;last=r;
 }
 h.after[i]=last;
 if(last)h.val+=0.7+double(last)/start;
 else h.ok++;
 return !last;
}
double rho=.04;
Fitness score(const Config &v) {
 Fitness h{};
 u layers[E]={},g=0;
 for(int i=0;i<nn;i++)if(v[i]){
  h.used++;g|=v[i];
  for(u k=v[i];k;k&=k-1)layers[countr_zero(k)]^=corners[i];
 }
 if(!g){h.val=1000;return h;}
 h.ne=popcount(g);
 for(int j=0;j<a;j++)h.faults+=violation(layers+j*b,b,1,da[j]);
 for(int j=0;j<b;j++)h.faults+=violation(layers+j,a,b,db[j]);
 h.val+=rho*h.faults;
 if(h.ne>h.used)h.val+=.08*(h.ne-h.used);
 u pool[M]={},p[E]={};
 for(int s=0;s<a*b;s++){
  pool[s/b]|=layers[s];p[s%b]|=layers[s];
 }
 auto fill=[&](u*p,int n,int*d){
  if(option&4)return;
  for(int j=0;j<n;j++){
   int h=steps[d[j]];
   p[j]|=((p[j]>>h)|(p[j]>>(2*h))|(p[j]>>(3*h)))&prmask[d[j]][0];
  }
 };
 fill(pool,a,da);fill(p,b,db);
 rw(3,pool,a,h,0);rw(3,p,b,h,1);
 for(int i=0;i<3;i++){
  for(int j=0;j<a*b;j++)p[j]=extract(layers[j],i);
  rw(2,p,a*b,h,2+i);
 }
 return h;
}
vector<u> seeds;
bool isgraph(u p) { if(p&~allowed)return false;
  for (int i = 0; i < a; i++)
    if (popcount((p >> (i * b)) & (bit(b) - 1)) == 1)
      return false;
  u base = 0;
  for (int i = 0; i < a; i++)
    base |= bit(b * i);
  for (int i = 0; i < b; i++)
    if (popcount(p & (base << i)) == 1)
      return false;
  return true;
}
u pick() {
  u r = seeds[randn(seeds.size())];
  if (randn(10) < 4)
    r |= seeds[randn(seeds.size())];
  if (randn(10) < 3)
    for (int i = 0; i < 6; i++) {
      auto s = r ^ bit(randn(a * b));
      if (isgraph(s) && s)
        r = s;
    }
  return r;
}
// Axis j has place value steps[j] in a base-four word.
void init() {
  for (int x = 1; x < Q; x++)
    for (int y = 1; y < Q; y++)
      for (int z = 1; z < Q; z++) {
        ids[nn] = 100 * x + 10 * y + z;
        for (int i : {0, x})
          for (int j : {0, y})
            for (int k : {0, z})
              corners[nn] |= bit(i * sq + j * Q + k);
        nn++;
      }
  for (int x = 0; x < Q; x++)
    for (int y = 0; y < Q; y++)
      for (int z = 0; z < Q; z++) {
        int s = x * sq + y * Q + z;
        prmask[0][x] |= bit(s);
        prmask[1][y] |= bit(s);
        prmask[2][z] |= bit(s);
        pos[0][s] = y * Q + z;
        pos[1][s] = x * Q + z;
        pos[2][s] = x * Q + y;
      }
  auto zero=[&](int i){return prmask[i][0];};
 mask0=(zero(0)&zero(1))|(zero(1)&zero(2))|(zero(0)&zero(2));
 for(int i=0;i<a;i++)for(int j=0;j<b;j++)if(da[i]!=db[j])allowed|=bit(i*b+j);
 for(int i=0;i<a;i++)for(int j=i+1;j<a;j++)for(int k=0;k<b;k++)for(int l=k+1;l<b;l++){
  u v=bit(i*b+k)|bit(i*b+l)|bit(j*b+k)|bit(j*b+l);
  if(isgraph(v))seeds.push_back(v);
 }
 u aux=0;
 if(popcount(allowed)<18){
  for(u k=allowed;k;k=(k-1)&allowed)if(isgraph(k))seeds.push_back(k);
 }else{
  for(int h=0;h<2000;h++){
   u v=(u(rng())|(u(rng())<<32))&allowed;
   for(int pass=0;pass<5;pass++){
    for(int i=0;i<a;i++){
     u r=(bit(b)-1)<<(i*b);
     if(popcount(v&r)==1)v&=~r;
    }
    for(int i=0;i<b;i++){
     u r=0;for(int j=0;j<a;j++)r|=bit(j*b+i);
     if(popcount(v&r)==1)v&=~r;
    }
   }
   if(v&&isgraph(v))seeds.push_back(v);
  }
 }
 assert(!seeds.empty());
}
// One JSON array per improvement. The second ordinary coordinate is
// renamed by 1 -> 2 -> 3 -> 1 in the note to simplify the support exchanges.
// The search uses the original names and is independent of that test.
void dump(const Config &c, Fitness f, int k) {
  cout << "[" << a << "," << b << ",[";
  bool first = 1;
  for (int j = 0; j < nn; j++)
    if (c[j]) {
      if (!first)
        cout << ",";
      first = 0;
      cout << "[" << ids[j] << "," << c[j] << "]";
    }
  cout << "]]" << endl;
  cerr << k;
  f.print(); cerr<<" faults "<<f.faults;
  cerr << "\n";
}
// Replace, exchange, add or delete an entire tag graph, or flip edges.
// An occupied tag vertex always retains at least two incident edges.
void mutate(Config &v) {
  int i = randn(nn), j = randn(nn);
  while (!v[i])
    i = randn(nn);
  int k = randn(100);
  if (k < 15) {
    swap(v[i], v[j]);
    return;
  }
  if (k < 32) {
    v[j] = pick();
    return;
  }
  if (k < 41) {
    v[i] = 0;
    return;
  }
  if (k < 47) {
    v[j] = v[i];
    return;
  }
  if (k < 55) {
    v[i] = pick();
    return;
  }
  u r = v[i];
  for (int step = 0; step < 40; step++) {
    int s = randn(a * b);
    u q = (k < 88) ? r ^ bit(s) : r ^ bit(s) ^ bit(randn(a * b));
    if (isgraph(q) && q && q != r) {
      v[i] = q;
      return;
    }
  }
  v[i] = pick();
}
int main(int argc,char **argv){
 string A=argv[1],B=argv[2];a=A.size();b=B.size();for(int i=0;i<a;i++)da[i]=A[i]-48;for(int j=0;j<b;j++)db[j]=B[j]-48;
 option=atoi(argv[3]);rho=atof(argv[4]);
  rng.seed(atoi(argv[5]));
  int reps=atoi(argv[6]),rounds=18000;
  assert(a >= 2 && b >= 2 && a <= M && b <= M);
  init();
  Config bc{};
  Fitness best{};
  best.val = 1e8;
  for (int i = 0; i < reps; i++) {
    Config v{};
    if (i % 3 == 2)
      v = bc;
    else {
      int t = min(nn, a * b + randn(5));
      for (int j = 0; j < t; j++)
        v[j] = pick();
      shuffle(v.begin(), v.begin() + nn, rng);
    }
    Fitness f = score(v);
    for (int k = 0; k < rounds; k++) {
      Config w = v;
      mutate(w);
      if (randn(10) == 0 && w != Config{})
        mutate(w);
      Fitness g = score(w);
      if (g.val < best.val) {
        best = g;
        bc = w;
        dump(w, g, i * rounds + k);
      }
      if (g.ok == 5 && g.used && g.faults==0) {
        return 0;
      }
      double temp = .16 * exp(-5.0 * k / rounds);
      if (g.val <= f.val ||
          double(rng()) / 4294967296. < exp((f.val - g.val) / temp)) {
        v = w;
        f = g;
      }
    }
  }
  return 1;
}
