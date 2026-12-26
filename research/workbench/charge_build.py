from pathlib import Path
src=Path('costsym.cpp').read_text()
dual=Path('dual.hpp').read_text()
dual=dual[:dual.index(' void build(')]+'};\nthread_local Prices prices;\n'+dual[dual.index('struct Demand'):]
# Every price is a nonnegative integer bounded by 10*scale.
top='''// Five binary inputs and three unrestricted tag alphabets.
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
using M=Mask;
const Cube cube;

// u is the set of words. d and t mark words of degree 2 and 3.
// q is the set of shattered pairs. The cost w equals its size.
struct Layer{M u,d,t,q;int w;};

// The input is just a list of proposed integer prices. We verify the
// weighted inequality on every individual layer before using any price.
// Each byte table gives a sum of word prices on eight consecutive bits.
'''+dual+'''
// Each worker checks a single union at a time. Nothing in this scratch
// space carries mathematical information from one test into the next.
thread_local vector<Layer> item;
thread_local vector<int> anchors,least;
thread_local int floor_rank;
thread_local M plane;
thread_local vector<M> triples;
bool triple_shattered(M s,M g){
 M a=0;
 for(;s;s&=s-1)a|=bit(countr_zero(s)&g);
 return popcount(a)==8;
}
thread_local vector<int> by[32];
using Part=vector<int>;
thread_local unordered_map<uint64_t,int> tab;

'''
src=top+src[src.index('struct Need'):src.index('int main(')]
src=src.replace('struct Demand{','// u_i marks the words still requiring at least i units of coverage.\nstruct Demand{')
src=src.replace('struct Need {','// A row (or column) of the grid has union u. Each word in d still\n// needs another occurrence there because its first layer gave degree 2.\nstruct Need {')
src=src.replace('int cover(M u,M d){','''// Exact optimum in a relaxation with no limit on future cells in this
// row and no conditions on the other rows. Each call either enlarges u
// or leaves it unchanged and strictly shrinks d.
int cover(M u,M d){''')
src=src.replace('constexpr int N=32;', '''// Every occupied cell costs at least one. All budgets are below 40,
// so one spare index is always available to introduce a fresh label.
constexpr int N=41;''')
src=src.replace('struct Grid{','template<bool Small> struct Grid{').replace('saveD[45]', 'saveD[N]').replace(' bool partial=false;','')
src=src.replace('if(r>=3||c>=3||x[r][c])','if((Small&&(r>=3||c>=3))||x[r][c])').replace('if(r>=3||c>=3||(banned(r,c)&item[k].q))','if((Small&&(r>=3||c>=3))||(banned(r,c)&item[k].q))')
src=src.replace('int rc=0,cc=0;for(', 'int rc=0,cc=0;if constexpr(Small)for(')
src=src.replace('if(n>=8){','if(Small&&n>=8){')
src=src.replace(' void put(int i,int j,int k,Need a,Need b){',' void put(int i,int j,int k,Need a,Need b){\n    assert(n<40 && !x[i][j]);')
src=src.replace(' bool possible(){',''' // Sum lower bounds on disjoint sets of future slots. The row and
 // column through an already filled slot are disjoint for this purpose.
 bool possible(){''')
src=src.replace(' bool violates(',''' // Two distinct rows cannot both cover all patterns of any triple.
 bool violates(''')
src=src.replace(' void opts(',''' // Enumerate all ways to supply a word on this row or column.
 // Empty labels are interchangeable. If an earlier choice already has
 // fewer options, stop counting and branch on that earlier choice.
 void opts(''')
src=src.replace('    for(int p=0;p<nr+nc;p++){','''    // First meet a degree-two obligation. Comparing at most five
    // tasks affects only the branching order, never the chosen options.
    for(int p=0;p<nr+nc;p++){''')
src=src.replace('if(!fixed){\n        for(int p=0;p<n;p++){','''// If those are all met, a degree-three word may still need
    // one move, in either of the tag directions.
    if(!fixed){
        for(int p=0;p<n;p++){''')
src=src.replace('    if(!fixed&&need.u1){','''    // Finally every word of the requested union needs four units.
    if(!fixed&&need.u1){''')
src=src.replace('vector<Part> parts(int n){', '''// All partitions of the anchors into rows, in order of first use.
// Independent partitions into columns give every possible placement.
vector<Part> parts(int n){''')
src=src.replace('exc.size()', 'anchors.size()').replace('k=exc[i]', 'k=anchors[i]')
src+='''
// Enumerate the nonempty minimum-degree-two subsets. Branch on the
// first excluded word, keeping its predecessors. Peel every vertex of
// degree below two. No eligible subset is lost by such a deletion.
void layers(M s,M keep,vector<Layer>& data){
 if(!s)return;
 M q=cube.shattered(s,2),d=s^cube.degree(s,3),t=0;
 for(M g=s&~d;g;g&=g-1){int v=countr_zero(g);if(popcount(cube.adjacent[v]&s)==3)t|=bit(v);}
 assert(q);
 Layer layer={s,d,t,q,popcount(q)};
 assert(prices.value(layer)<=scale*layer.w);
 data.push_back(layer);
 for(M g=s&~keep;g;g&=g-1){
   M v=bit(countr_zero(g)),r=s^v;
   for(;;){M a=cube.degree(r,2);if(a==r)break;r=a;}
   if(!(keep&~r))layers(r,keep|0u,data);
   keep|=v;
 }
}
struct Stats{
 uint64_t tests=0,priced=0,runs=0,nodes=0,tries=0;
 void add(Stats s){
   tests+=s.tests;priced+=s.priced;runs+=s.runs;nodes+=s.nodes;tries+=s.tries;
 }
};

template<bool Small> void check(const vector<Layer>&data,int w,Stats &stats){
 assert(w<40);
 ++stats.tests;
 if(4*prices.sum(plane)>w*scale){++stats.priced;return;}
 item.clear();tab.clear();
 for(auto &v:by)v.clear();
 // Discard a layer if the residual price alone exceeds the budget.
 for(auto l:data)if(l.w<=w&&Demand{plane,plane,plane,plane}.add(l).bound()<=(w-l.w)*scale)item.push_back(l);
 sort(item.begin(),item.end(),[](auto a,auto b){return tie(a.w,a.u)<tie(b.w,b.u);});
'''
src=src.replace('keep|0u','keep')
old=Path('costsym.cpp').read_text()
src+=old[old.index(' for(int k=0;k<int(item.size());k++)for(M z='):old.index(' array<int,5> per=')]
src=src.replace('{cout<<"NONE "<<plane<<" "<<w<<" 0 0 0"<<endl;return 0;}','return;').replace('if(mandatory.empty()){cout<<"NO FORCE "<<plane<<endl;return 0;}','assert(!mandatory.empty());')
src=src.replace(' vector<vector<int>> mandatory;', ''' // At a word of degree i=2 or 3 in the union, every i-bit set
 // must fail to be shattered in some layer containing that word.
 // Other words simply have to occur.
 vector<vector<int>> mandatory;''')
src+='''
 // By a bit symmetry preserving U, minimize the index of the first
 // layer present from the first mandatory list. least[k] tests whether
 // an image of layer k would give a still smaller such index.
 for(const auto &table:cube.moves){
     auto image=[&](M x){M res=0;for(;x;x&=x-1)res|=bit(table[countr_zero(x)]);return res;};
     if(image(plane)!=plane)continue;
     for(int k=0;k<lim;k++)if(auto p=ids.find(image(item[k].u));p!=ids.end())least[k]=min(least[k],p->second);
 }
 // Place one mandatory layer, optionally more when a short list is
 // available. The grid search handles everything left unspecified.
'''
src+=old[old.index(' vector<vector<int>> starts;'):old.index(' cerr<<"items "')]
src+='''
 for(auto &seed:starts){
 anchors=seed;
 floor_rank=lim;
 for(int k:seed)if(ids.count(item[k].u))floor_rank=min(floor_rank,k);
 assert(floor_rank<lim);
 if(any_of(seed.begin(),seed.end(),[](int k){return least[k]<floor_rank;}))continue;
 auto ps=parts(anchors.size());
 for(auto &p:ps)for(auto &q:ps){
    if(q<p)continue; // exchange the two tag axes
    if(Small&&(*max_element(p.begin(),p.end())>=3||*max_element(q.begin(),q.end())>=3))continue;
    set<pair<int,int>> pairs;
    for(int i=0;i<int(anchors.size());i++)pairs.insert({p[i],q[i]});
    if(pairs.size()!=anchors.size())continue;
    Grid<Small> grid;
    if(grid.solve(p,q,w)){
       cerr<<"Unexpected grid for union "<<plane<<", budget "<<w<<", ternary "<<Small<<endl;
       abort();
    }
    ++stats.runs;stats.nodes+=grid.nodes;stats.tries+=grid.tries;
 }
 }
}

// A triangle and a disjoint edge have degrees 1,1,2,2,2 and the
// two vertices of degree one are adjacent. Check both conditions.
bool exceptional(){
 if(triples.size()!=4)return false;
 array<int,5> deg{};
 for(M t:triples)for(int i=0;i<5;i++)deg[i]+=!(t&bit(i));
 M endpoints=0;
 for(int i=0;i<5;i++)if(deg[i]==1)endpoints|=bit(i);
 sort(deg.begin(),deg.end());
 return deg==array<int,5>{1,1,2,2,2}&&find(triples.begin(),triples.end(),31u^endpoints)!=triples.end();
}
struct Case{int t;M u;array<int,32> weights{};};
struct Result{Stats all,small;uint64_t layers=0;};
Result verify(const Case&job){
 plane=job.u;
 copy(job.weights.begin(),job.weights.end(),prices.price);
 prices.settable();
 triples.clear();
 for(M g=1;g<32;g++)if(popcount(g)==3&&triple_shattered(plane,g))triples.push_back(g);
 int t=job.t,j=popcount(cube.shattered(plane,2));
 assert(int(triples.size())==t);
 vector<Layer> data;
 layers(plane,0,data);
 Result r;
 r.layers=data.size();
 // z = W - 3j + 2t. Check z >= ceil(7-5t/2).
 int general=7-5*t/2;
 constexpr int stronger[]={10,8,6,2,-2,-4,-5};
 int ternary=stronger[t]-int(exceptional());
 assert(ternary>=general);
 // At t=0 we check the sharp bound W >= 40 even without a cap.
 if(t==0)general=10;
 check<false>(data,3*j+general-2*t-1,r.all);
 if(ternary>general)check<true>(data,3*j+ternary-2*t-1,r.small);
 return r;
}
'''
Path('charge_template.cpp').write_text(src)
