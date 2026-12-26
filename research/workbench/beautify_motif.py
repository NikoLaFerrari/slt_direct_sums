from pathlib import Path
src=Path('motif_enum.cpp').read_text()
s=src.replace('#include <array>','#include <array>\n#include <cstdlib>').replace('constexpr int ref=2;','bool use_symmetry=true;')
s=s.replace('vector<array<int,27>> sym;','').replace('vector<vector<I>> transitions;','')
s=s.replace('for(auto &p:action){','if(!use_symmetry)return true;\n for(auto &p:action){')
s=s.replace('void make_blocks(){','''// Reduce each edge layer by inclusion while preserving exactly its
// set of triples avoiding the reference symbol 2. This keeps both tag
// moves at those triples and can only decrease the dimension.
void make_blocks(){''')
s=s.replace(' int low=100,common=0,n=0;', ''' // At a tag vertex of degree two, the layers have the same set of
 // nonreference triples. They cannot share an even vector. Count their
 // joint rank on three inputs and the ranks of their common pair graphs.
 int low=100,common=0,n=0;''')
s=s.replace('bool has_cube(array<M,4> v,int n){','''// Exact peeling on one tag and three ordinary inputs. Alternate
// peeling each ordinary slice with removing all tag singletons.
bool has_cube(array<M,4> v,int n){''')
s=s.replace(' bool shadow(int j)const{',''' // Exact peeling on both tags and the ordinary pair omitting j.
 // In each pass peel the pair within each edge layer. On each end
 // of a tag edge keep only pairs also seen on a different incident edge.
 bool shadow(int j)const{''')
s=s.replace('void k34(State s,int i,int type){','''// Up to relabeling, the four degree-two columns have row pairs
// 01,01,02,02 or 01,01,02,12. Each column has rank exactly two:
// the four ranks are at least two apiece and sum to at most eight.
void k34(State s,int i,int type){''')
s=s.replace('void paths33(){','''// The seven-edge graph has two length-three paths between its
// degree-three vertices and a direct edge. Each internal degree-two
// vertex can consume at most three dimensions, because the other two
// vertices on its side cost at least two and three, respectively.
void paths33(){''')
s=s.replace('void missing33(){','''// The eight-edge 3 by 3 graph has its (2,2) edge absent.
// Every individual layer costs one. At any vertex the union costs
// exactly its degree, by summing on that side. For one of its outer
// edges x, t[x][a] lists the completions b of a degree-three vertex.
// The nonreference mask of b must lie between the symmetric
// difference and union of the masks of x and a.
void missing33(){''')
s=s.replace(' string op=argc>1?argv[1]:"all";',''' if(argc==2&&string(argv[1])=="--no-symmetry")use_symmetry=false;
 else if(argc!=1){cerr<<"usage: check_two_tags [--no-symmetry]"<<endl;return 2;}''')
s=s.replace('if(op=="all"||op=="7")','').replace('if(op=="all"||op=="8")','').replace('if(op=="all"||op=="34")','')
s=s.replace(' bool high(int i,int j,int id)const{\n  return !(P[id].h&~(ha[i]&hb[j]));\n }','')
s=s.replace(' array<int,4> ha={},hb={},da={},db={};','').replace('  ha[i]|=P[id].h;hb[j]|=P[id].h;\n  da[i]++;db[j]++;','')
s=s.replace('layer. On each end','layer. On each end').replace('K34 subgraph','Subgraph of K34, type').replace('K33 minus matching of size two:', 'K33 minus matching of size two,').replace('K33 minus an edge:','K33 minus an edge,')
s=s.rstrip()[:-1]+'''cout<<"No surviving two-tag trace."<<endl;
 return 0;
}
'''
Path('project/search/check_two_tags.cpp').write_text(s)
