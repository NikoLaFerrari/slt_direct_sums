from pathlib import Path
src=Path('ord3.cpp').read_text()
src=src[src.index('int sh[256]'):src.index('int main(){')]
top='''// Four nonbinary positions and three bits, with one ternary position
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
using M=uint32_t;
constexpr int pairMask[3]={3,5,6};
// Each byte corresponds to one level of A. sh[s][k] marks the k-sets
// shattered by the eight-bit mask s, in increasing order of bit set.
'''
src=top+src.replace('((int[]){3,5,6})','pairMask')
src=src.replace('M peel(M s){','''// Levels 0 and 1 of the distinguished ternary position A must
// have an A move. Each word needs at least two ordinary moves.
M peel(M s){''')
src=src.replace('bool possible(M s){','''// An ordinary degree-two word requires a cycle of cells. Each
// rectangle must therefore be absent at some layer carrying it.
// For a word of degree two or three the same holds for every
// three-position binary box, since it needs at least two cells.
// Test avoidance by deleting one pattern, then peeling.
bool possible(M s){''')
src+='''
vector<M> unions(){
 vector<M> found;
 unsigned total=0,orbits=0,avoided=0;
 // Swap levels 0 and 1 first to impose a<=b. The central level c
 // has to contain their symmetric difference. A candidate is retained
 // only if it is least among all images with the same ordering.
 for(int a=0;a<256;a++)for(int b=a;b<256;b++){
    int forced=a^b;
    for(int c=forced;c<256;c=(c+1)|forced){
       M s=a+(b<<8)+(c<<16);if(!s||!valid(s))continue;
       total++;
       bool canon=true;
       for(auto &g:sym){M v=image(s,g);if((v&255)>(v>>8&255))continue;if(v<s){canon=false;break;}}
       if(!canon)continue;
       orbits++;if(!possible(s))continue;
       avoided++;
       // A bit vertex of degree one would force all three remaining
       // tag moves at every lift and a common bit neighbor.
       int h=a|b|c;
       bool ok=true;
       for(int i=0;i<8;i++)if(h>>i&1)if(popcount(unsigned(h&bitadj[i]))<2)ok=false;
       if(ok)found.push_back(s);
    }
 }
 assert(total==260009&&orbits==6461&&avoided==1935&&found.size()==1902);
 return found;
}
// Price data are proposals only. The inequality for every layer
// is checked before any bound is used.
'''
dual=Path('dual.hpp').read_text()
src+=dual[:dual.index(' void build(')]+'};\nPrices prices;\n'+dual[dual.index('struct Demand'):]
grid=Path('ordlim.cpp').read_text()
grid=grid[grid.index('vector<Layer> item;'):]
grid=grid.replace('void listsub(M s,M keep){','''// Branch on the first omitted word, protecting its predecessors.
// Peel only forced deletions, as for the union itself.
void listsub(M s,M keep){''')
i=grid.index('vector<M> triples;');j=grid.index('vector<int> by[32]',i)
grid=grid[:i]+grid[j:]
grid=grid.replace('int cover(M u,M d){','''// u contains the words already on one line and d those still
// needing a second copy. Relax future obligations to degree-two
// words only. The recursion enlarges u or decreases d at fixed u.
int cover(M u,M d){''')
grid=grid.replace('constexpr int N=42; int cap=41,nrow=3,ncol=3,cr=1,ccol=1;', '''constexpr int N=5; // a spare index after the last column
int nrow=3,ncol,cr,ccol,firstrow;
// The ternary grid has no forced labels in this relaxation.
// The other grid has one free label (0) on its ternary row tag,
// and no free labels on its four-valued column tag.
// An occurrence requiring both grid moves can pay one unit.
// With one compulsory move it can pay at most two.
''')
grid=grid.replace('int nr=cr,nc=ccol','int nr=firstrow,nc=0').replace('saveD[45]','saveD[12]').replace('Edge es[N];','Edge es[12];').replace('unsigned char setA[N];','unsigned char setA[12];')
grid=grid.replace('bool partial=false;', '')
grid=grid.replace('saveD[n]=need;','assert(n<12&&!x[i][j]);saveD[n]=need;')
grid=grid.replace(' bool possible(){',''' // Lower bounds on remaining cost from disjoint sets of slots.
 // A fresh line costs at least two, as every cost-one layer has
 // a degree-two word (checked explicitly when loading the layers).
 bool possible(){''')
grid=grid.replace(' bool violates(',''' // Test the union of each row, and separately each column.
 // A pure bit triple cannot be repeated. For a bit pair the
 // bipartite graph between A and the line labels must be a forest.
 // Thus no two lines can share two full levels of A, and no three
 // lines can each have two or more full levels.
 bool violates(''')
grid=grid.replace('int six=0,all=0;','int six=0;')
grid=grid.replace(' void opts(',''' // All possible additions meeting one obligation. A limit is
 // used only when comparing branching options. If reached, keep
 // the previously computed complete list instead.
 void opts(''')
grid=grid.replace(' bool dfs(){',''' // First meet single-direction obligations. Then meet any
 // degree-three obligations, using either grid direction. Last,
 // choose any word that has not yet received four units.
 bool dfs(){''')
grid=grid.replace('if(argc>5&&idx%atoi(argv[5])!=atoi(argv[4]))continue;','')
i=grid.index('int main(int argc,char **argv){')
setup='''
uint64_t nodes=0,tries=0,priced=0;
// A representative of every solution can be chosen to minimize
// the smallest layer index used from the first mandatory list.
// least[k] tests whether a symmetry preserving U could lower it.
void verify_grid(M s,int w,bool mixed,const vector<Layer>& data){
 plane=s; ncol=mixed?4:3;cr=mixed?1:3;ccol=mixed?0:3;firstrow=mixed?1:0;
 for(auto &v:by)v.clear();
 item.clear();tab.clear();assert(w<=27);
 if(4*prices.sum(plane)>w*scale){priced++;return;}
 for(auto l:data)if(l.w<=w&&Demand{plane,plane,plane,plane}.add(pay(l,false,mixed)).bound()<=(w-l.w)*scale)item.push_back(l);
'''
grid=grid[:i]+setup+grid[grid.index(' sort(item.begin()',i):]
grid=grid.replace('cout<<"NONE "<<plane<<" "<<w<<" 0 0 0"<<endl;return 0;', 'return;')
grid=grid.replace('if(mandatory.empty()){cout<<"NO FORCE "<<plane<<endl;return 0;}','assert(!mandatory.empty());')
grid=grid.replace('chosen.size()<5&&opts.size()<=12', 'chosen.size()<(plane==462607?1u:5u)&&opts.size()<=12')
grid=grid.replace('cerr<<"items "<<item.size()<<" start "<<starts.size()<<endl;', '')
grid=grid.replace('int k=0; long long nodes=0,tries=0;','')
grid=grid.replace('int idx=k++;','')
grid=grid.replace('exc.size()+cr','exc.size()+firstrow').replace('exc.size()+ccol','exc.size()')
grid=grid.replace('if(cr)for(auto &p:ps)p.erase(p.begin());','if(firstrow)for(auto &p:ps)p.erase(p.begin());').replace('if(ccol)for(auto &q:qs)q.erase(q.begin());','')
i=grid.index('    if(grid.nodes>1||good){')
grid=grid[:i]+'''    nodes+=grid.nodes;tries+=grid.tries;
    if(good){cerr<<"Unexpected grid at "<<plane<<" budget "<<w<<" columns "<<ncol<<endl;abort();}
 }
 }
}
'''
grid=grid.replace('exc','anchors').replace('anchorsluded','excluded').replace('anchorsee','excee')
src+=grid
src+='''
// These exceptional masks are sent to the separate proof checker.
// The budgets are always recomputed, including those for the list.
const set<M> sat33={'''+','.join(l.split()[0] for l in open('go3.pending'))+'''};
const set<M> sat34={1785663,1793887,4144923,4144925,16718619};

int main(int argc,char **argv){
 if(argc!=2){cerr<<"Expected mixed_three_prices.txt"<<endl;return 2;}
 init();
 auto masks=unions();
 ifstream in(argv[1]);
 assert(in);
 unsigned sent=0,done=0;
 uint64_t count=0;
 for(M s:masks){
    M key=0;in>>key;assert(in&&key==s);
    item.clear();listsub(s,0);
    vector<Layer> data;data.swap(item);
    count+=data.size();
    auto u=metrics(s);
    for(bool mixed:{false,true}){
       prices={};
       for(M g=s;g;g&=g-1){
         int &v=prices.price[countr_zero(g)];
         in>>v;assert(in&&0<=v&&v<=10*scale);
       }
       prices.settable();
       for(auto l:data){
           assert(l.w>0 && (l.w>1||l.d));
           assert(prices.value(pay(l,false,mixed))<=l.w*scale);
       }
       int budget=u.w+(mixed?15:13)-4*u.tb-2*u.tm;
       if(!mixed)budget=max(budget,3*u.w-6*u.tb-2*u.tm);
       if((mixed?sat34:sat33).contains(s)){
           cout<<(mixed?"TTQ":"TTT")<<" "<<s<<" "<<budget<<endl;
           sent++;
       }else verify_grid(s,budget,mixed,data);
    }
    if(++done%50==0)cerr<<"Checked "<<done<<" unions, "<<nodes<<" nodes"<<endl;
 }
 in>>ws;assert(in.eof());
 assert(sent==sat33.size()+sat34.size());
 cerr<<"Verified "<<masks.size()<<" unions, "<<count<<" layers, "<<priced<<" price bounds, "<<nodes<<" nodes, "<<tries<<" candidates, "<<sent<<" SAT cases."<<endl;
}
'''
Path('project/search/mixed_three.cpp').write_text(src)
