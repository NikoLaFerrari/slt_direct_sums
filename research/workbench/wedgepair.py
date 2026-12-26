from wedge import *
def gen(V,n):
 V=[w[:5]+(0,)*(n-5)for w in V]
 ids={};fs=[];scan=[]
 groups=list(combinations(range(n),4))
 for S in groups:
  T=sorted({project(w,S) for w in V})
  for p in T:
   r=len(ids)
   ids[S,p]=r
   scan.append(tuple(S))
   for j in range(4):fs.append([4*(r+T.index(q)-T.index(p))+j for q in T if q[:j]+q[j+1:]==p[:j]+p[j+1:] and q!=p])
 G=[]
 for w,L in boundary(V):
  H=[0]*(n*16**2)
  for S in groups:
    val=ids[S,project(w,S)];mask=sum(1<<j for j in S)
    for i,j in enumerate(S):H[mask*n+j]=val*4+i
  G.append((L,H))
 return groups,ids,fs,G
def export(V,n,path):
 groups,ids,fs,G=gen(V,n)
 with open(path,'w') as f:
  print(len(ids),len(G),n,len(groups),file=f)
  for L in fs:print(len(L),*L,file=f)
  for S in groups:print(*S,file=f)
  for L,H in G:
   print(sum(1<<j for j in L),*H,file=f)
 print('size',len(V),len(ids),len(G),n,flush=True)
if __name__=="__main__":
 V=data(sys.argv[1])
 export(V,int(sys.argv[2]),sys.argv[3])
 s=Path('wedgeexact.cpp').read_text()
 i=s.index('int n,m;');j=s.index('// Line nodes',i)
 s=s[:i]+r'''int n,m,ns,size0,na;
struct Matching{
 int p[1600];int swaps[1600][8];
};
int lists[70][4],proj[1600][2048],act[1600],pm[70];
void input(){
 cin>>size0>>m>>ns>>na;
 n=2*size0;
 assert(n*4<MAX&&ns<=8);
 sl.resize(4*n);
 for(int j=0;j<4*size0;j++){
   int h;cin>>h;for(int u=0;u<h;u++){
    int i;cin>>i;sl[j].push_back(i);sl[j+4*size0].push_back(i+4*size0);
   }
 }
 for(int j=0;j<na;j++)for(int k=0;k<4;k++){cin>>lists[j][k];pm[j]|=1<<lists[j][k];}
 for(int j=0;j<m;j++){
  cin>>act[j];
  for(int i=0;i<256*ns;i++)cin>>proj[j][i];
 }
 assert(cin);
}
''' +s[j:]
 i=s.index('int score(');j=s.index(' fill(col',i)
 s=s[:i]+r'''
int score(const Matching &t,int log=0){
 iota(G,G+nlines,0);fill(alive,alive+n,1);
 fill(cnt,cnt+nlines,0);fill(xr,xr+nlines,0);
 fill(num,num+4*n,1);
 K=1;
 for(int j=0;j<m;j++){
  const int *tau=t.swaps[j];
  int target=t.p[j];
  for(int id=0;id<na;id++){
   int mask=0;for(int q:lists[id])mask|=1<<tau[q];
   for(int q:lists[id]){
    int x=proj[j][ns*pm[id]+q];
    int y=4*size0+proj[target][ns*mask+tau[q]];
    int i=LI[x],k=LI[y];
    unite(G,i,k);
    edge[K]=K+1;endp[K]=x;cnt[i]++;num[x]++;xr[i]^=K++;
    edge[K]=K-1;endp[K]=y;cnt[k]++;num[y]++;xr[k]^=K++;
   }
  }
 }
''' +s[j:]
 i=s.index('int main(')
 s=s[:i]+r'''
mt19937 rng;
bool okay(const Matching&t,int j){
 int k=0;
 for(int i=0;i<ns;i++)if(act[j]&(1<<i))k|=1<<t.swaps[j][i];
 return (k|act[t.p[j]])!=k;
}
void reroll(Matching&t,int j){
 do{shuffle(t.swaps[j],t.swaps[j]+ns,rng);}while(!okay(t,j));
}
void out(const Matching&t){
 for(int i=0;i<m;i++){
  cout<<t.p[i]<<" ";for(int j=0;j<ns;j++)cout<<t.swaps[i][j];cout<<" ";
 }
 cout<<endl;
}
int main(int argc,char**argv){
 input();pre();rng.seed(atoi(argv[1]));int best=100000;
 for(int r=0;r<atoi(argv[2]);r++){
  Matching t={};
  iota(t.p,t.p+m,0);
  if(r%2==0)shuffle(t.p,t.p+m,rng);
  for(int i=0;i<m;i++){
   iota(t.swaps[i],t.swaps[i]+ns,0);
   if(r%2==0)reroll(t,i);
   else{
    int j=rng()%5;while(!(act[i]&(1<<j)))j=rng()%5;
    swap(t.swaps[i][j],t.swaps[i][5+rng()%(ns-5)]);
   }
  }
  int curr=score(t);cerr<<"initial "<<r<<" "<<curr<<endl;
  int rounds=atoi(argv[3]);
  for(int k=0;k<rounds;k++){
   int a=rng()%m,b=rng()%m;
   int pa=t.p[a],pb=t.p[b],aa[8],bb[8];
   copy(t.swaps[a],t.swaps[a]+ns,aa);copy(t.swaps[b],t.swaps[b]+ns,bb);
   int f0=rng()%10;
   if(f0<3)swap(t.p[a],t.p[b]);
   if(f0==4)reroll(t,a);
   if(f0>4){
     int x=rng()%ns,y=rng()%ns;while(y==x)y=rng()%ns;
     swap(t.swaps[a][x],t.swaps[a][y]);
   }
   if(!okay(t,a))reroll(t,a);if(!okay(t,b))reroll(t,b);
   auto f=score(t);
   if(f<best){
    best=f;cerr<<r<<" "<<k<<" score "<<f<<" ";score(t,1);cerr<<endl;
    cout<<f<<" ";out(t);
   }
   if(!best)return 0;
   double temp=14*exp(-5.*k/rounds);
   if(f<=curr||rng()/4294967296.<exp((curr-f)/temp))curr=f;
   else{
    t.p[a]=pa;t.p[b]=pb;copy(aa,aa+ns,t.swaps[a]);copy(bb,bb+ns,t.swaps[b]);
   }
  }
 }
}
'''
 Path('wedgepair.cpp').write_text(s)
