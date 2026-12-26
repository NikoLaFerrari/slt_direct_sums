#include <cassert>
#define main none
#include "ord3.cpp"
#undef main
#include "dual.hpp"

vector<Layer> item;
void listsub(M s,M keep){
 if(!s)return;
 item.push_back(metrics(s));assert(item.back().w>0);
 for(M g=s&~keep;g;g&=g-1){M v=flag(countr_zero(g));M a=peel(s^v);if(!(keep&~a))listsub(a,keep);keep|=v;}
}
vector<int> exc;vector<int> least;int floor_rank=0;
M plane=0;
vector<M> triples;
int triple_shattered(M s,M g){int a=0;for(;s;s&=s-1)a|=1u<<(countr_zero(s)&g);return popcount(unsigned(a))==8;}

vector<int> by[32];
using Part=vector<int>;
unordered_map<uint64_t,int> tab;
struct Need {
 M u=0,d=0;
 int cost=0;
};
int cover(M u,M d){
 if(!d)return 0;
 uint64_t key=uint64_t(u)<<32|d;
 if(auto p=tab.find(key);p!=tab.end())return p->second;
 int w=countr_zero(d),best=100;
 for(int k:by[w]){
    auto [x,y,t,q,p,c,tb,tm]=item[k];
    if(c>=best)break;
    M e=(d&~x)|(y&~u);
    int val=c+cover(u|x,e);
    best=min(best,val);
    if(best==1)break;
 }
 return tab[key]=best;
}
Need add(Need s,int k,bool force){
 auto &l=item[k];
 s.d=(s.d&~l.u)|((force?l.u:l.d)&~s.u);s.u|=l.u;
 s.cost=cover(s.u,s.d);
 return s;
}
constexpr int N=42; int cap=41,nrow=3,ncol=3,cr=1,ccol=1;
Layer pay(Layer o,bool xr,bool xc){
 if(xr&&xc)o.d=o.u,o.t=0;
 else if(xr||xc)o.t=o.u&~o.d;
 return o;
}
Layer bill(Layer o,int i,int j){return pay(o,i>=cr,j>=ccol);}

struct Edge{int r,c,k;};
struct Grid{
 int nr=cr,nc=ccol,n=0,st=0;
 Need row[N]{},col[N]{};
 Edge es[N];
 int x[N][N]{};
 long long nodes=0,tries=0;
 int budget;Demand need{plane,plane,plane,plane},saveD[45];
 bool partial=false;
 int lowr=0,lowc=0;
 void put(int i,int j,int k,Need a,Need b){
    saveD[n]=need;need=need.add(bill(item[k],i,j));es[n++]={i,j,k};
    x[i][j]=k+1;
    st+=item[k].w;
    nr=max(nr,i+1);nc=max(nc,j+1);
    lowr+=a.cost-row[i].cost;lowc+=b.cost-col[j].cost;
    row[i]=a;col[j]=b;
 }
 void pop(int i,int j,int r,int c,Need a,Need b){
    st-=item[es[--n].k].w;need=saveD[n];
    x[i][j]=0;
    nr=r;nc=c;
    lowr+=a.cost-row[i].cost;lowc+=b.cost-col[j].cost;
    row[i]=a;col[j]=b;
 }
 bool possible(){
    int cost=budget-st;
    if(need.bound()>scale*cost||max(lowr,lowc)>cost)return false;
    for(int p=0;p<n;p++)if(row[es[p].r].cost+col[es[p].c].cost>cost)return false;
    for(int r=0;r<nr;r++)if(row[r].d){
        if(lowc+2>cost){
           bool yes=false;
           for(int c=0;c<nc;c++)if(!x[r][c])yes=true;
           if(!yes)return false;
        }
    }
    for(int c=0;c<nc;c++)if(col[c].d){
        if(lowr+2>cost){
           bool yes=false;
           for(int r=0;r<nr;r++)if(!x[r][c])yes=true;
           if(!yes)return false;
        }
    }
    return true;
 }
 // Pairs for which the new edge creates a cycle.
 M banned(int r,int c){
    if(r==nr||c==nc)return 0;
    M reach[2*N]={};
    reach[r]=4095;
    while(true){
        int m=0;
        for(int p=0;p<n;p++){
            auto [i,j,k]=es[p];
            M q=item[k].q;
            M a=reach[i],b=reach[N+j],v=(a^b)&q;
            if(v){
                reach[i]|=v;reach[N+j]|=v;
                m++;
            }
        }
        if(!m)return reach[N+c];
    }
 }
 bool violates(Need *rs,int n,int pos,M add){
   int a=add&255,b=add>>8&255,c=add>>16;
   bool pure=sh[a|b|c][3];int x=sh[a][2],y=sh[b][2],z=sh[c][2];
   int u=x&y,v=x&z,w=y&z;
   if(!(pure||u||v||w))return false;
   int six=0,all=0;
   for(int i=0;i<n;i++)if(i!=pos){
      M r=rs[i].u;
      if(pure&&sh[(r|r>>8|r>>16)&255][3])return true;
      int X=sh[r&255][2],Y=sh[r>>8&255][2],Z=sh[r>>16][2];
      if((u&X&Y)||(v&X&Z)||(w&Y&Z))return true;
      int p=X&Y,q=X&Z,t=Y&Z;
      if(((u|v|w)&six&(p|q|t)))return true;
      six|=p|q|t;
   }
   return false;
 }
 // R at each edge is the subset of A giving both values of a bit.
 // With fewer than two labels the edge is absent from every 3-core.
 bool cube3(){
    if(n<4)return false;
    auto last=item[es[n-1].k].q;
    if(n>int(exc.size())&&last<8)return false;
    for(int dir=0;dir<3;dir++){
       M f=(1u<<3|1u<<6|1u<<9)<<dir;
       if(n>int(exc.size())&&!(last&f))continue;
       unsigned char setA[N];int m=0;
       for(int p=0;p<n;p++){
          M a=item[es[p].k].q&f;
          int s=(a&(1u<<(dir+3))?3:0)|(a&(1u<<(dir+6))?5:0)|(a&(1u<<(dir+9))?6:0);
          setA[p]=s;m+=bool(s);
       }
       if(m<4)continue;
       while(m>=4){
          int r1[N]{},c1[N]{},r2[N]{},c2[N]{};
          for(int p=0;p<n;p++)if(setA[p]){
             auto [r,c,k]=es[p];int a=setA[p];r2[r]|=r1[r]&a;c2[c]|=c1[c]&a;r1[r]|=a;c1[c]|=a;
          }
          bool changed=false;
          for(int p=0;p<n;p++)if(setA[p]){
             auto [r,c,k]=es[p];int a=setA[p]&r2[r]&c2[c];
             if(popcount(unsigned(a))<2)a=0,m--;
             if(a!=setA[p])setA[p]=a,changed=true;
          }
          if(n>int(exc.size())&&!setA[n-1])break;
          if(!changed)return true;
       }
    }
    return false;
 }
 struct Choice {int r,c,k;Need a,b;};
 void opts(vector<Choice>&out,int t,int w,bool isrow,int limit=INT_MAX){
    int q=isrow?nc:nr;
    for(int l=0;l<=q;l++){
        int r=isrow?t:l,c=isrow?l:t;
        if(r>=nrow||c>=ncol||x[r][c])continue;
        if((r==nr&&lowr+2+st>budget)||(c==nc&&lowc+2+st>budget))continue;
        int rem=budget-st-max(lowr-row[r].cost,lowc-col[c].cost);
        if(rem<=0)continue;
        
        int rc=0,cc=0;for(int z=0;z<ncol;z++)rc+=x[r][z]!=0; for(int z=0;z<nrow;z++)cc+=x[z][c]!=0;
        M ban=banned(r,c);
        if(ban==4095)continue;
        for(int k:by[w]){
            auto &o=item[k];
            if(o.w>rem)break;if(least[k]<floor_rank)continue;
            if(o.q&ban)continue;
            
            if(rc==ncol-1&&((row[r].d&~o.u)||((c>=ccol?o.u:o.d)&~row[r].u)))continue;
            if(cc==nrow-1&&((col[c].d&~o.u)||((r>=cr?o.u:o.d)&~col[c].u)))continue;
            tries++;if(need.add(bill(o,r,c)).bound()>(budget-st-o.w)*scale)continue;
            Need a=add(row[r],k,c>=ccol);
            if(a.cost+lowr-row[r].cost+st+o.w>budget)continue;
            Need b=add(col[c],k,r>=cr);
            if(b.cost+lowc-col[c].cost+st+o.w>budget)continue;
            if(a.cost+b.cost+st+o.w>budget)continue;
            if(violates(row,nr,r,a.u)||violates(col,nc,c,b.u))continue;
            out.push_back({r,c,k,a,b});
            if(int(out.size())>=limit)return;
        }
    }
 }
 bool dfs(){
    nodes++;
    if(!possible()||cube3())return false;
    if(n>=nrow*ncol-1){
       if(n==nrow*ncol&&need.u1)return false;
       // With one edge left, its maximum useful contribution at a word
       // of degree at most 3 or 2 in U is only two or one, respectively.
       for(M g=need.u2;g;g&=g-1){int w=countr_zero(g);int d=0;
         d=degree(w,plane);
         if(d==2||(d==3&&(need.u3>>w&1)))return false;
       }
    }
    vector<Choice> cmd,cur;bool fixed=false;
    vector<array<int,4>> tasks;
    for(int p=0;p<nr+nc;p++){
        bool rr=p<nr;int r=rr?p:p-nr;
        Need a=rr?row[r]:col[r];
        if(!a.d)continue;
        M key=a.d;
        int best=-1;
        for(M g=key;g;g&=g-1){
            int w=countr_zero(g);
            if(best<0||by[w].size()<by[best].size())best=w;
        }
        tasks.push_back({a.cost*1000+int(by[best].size()),r,best,int(rr)});
    }
    sort(tasks.begin(),tasks.end());
    int tests=0;
    for(auto [prio,i,w,rr]:tasks){
        cur.clear();opts(cur,i,w,rr,fixed?int(cmd.size()):INT_MAX);
        if(cur.empty())return false;
        if(!fixed||cur.size()<cmd.size()){cmd.swap(cur);fixed=true;}
        if(cmd.size()==1||++tests>=5)break;
    }
    if(!fixed){
        for(int p=0;p<n;p++){
            auto [i,j,k]=es[p];
            M missing=item[k].t;
            for(int q=0;q<n;q++)if(q!=p&&(es[q].r==i||es[q].c==j))missing&=~item[es[q].k].u;
            if(missing){
                int w=countr_zero(missing);
                opts(cmd,i,w,true);opts(cmd,j,w,false);
                if(cmd.empty())return false;
                fixed=true;break;
            }
        }
    }
    if(!fixed&&need.u1){
        M z=need.u1;int best=countr_zero(z);
        for(;z;z&=z-1)if(by[countr_zero(z)].size()<by[best].size())best=countr_zero(z);
        for(int i=0;i<=nr;i++)opts(cmd,i,best,true);
        if(cmd.empty())return false;
        fixed=true;
    }
    if(!fixed){
        cout<<"FOUND "<<st<<" cost grid "<<nr<<" "<<nc<<endl;
        for(int i=0;i<nr;i++){for(int j=0;j<nc;j++)cout<<(x[i][j]?item[x[i][j]-1].u:0)<<" ";cout<<"\n";}
        return true;
    }
    for(auto [r,c,k,a,b]:cmd){
        int orr=nr,occ=nc;
        auto va=row[r],vb=col[c];
        put(r,c,k,a,b);
        if(dfs())return true;
        pop(r,c,orr,occ,va,vb);
    }
    return false;
 }
 bool solve(Part p,Part q,int w){
    budget=w;
    for(int i=0;i<int(exc.size());i++){
        int r=p[i],c=q[i],k=exc[i];
        if(r>=nrow||c>=ncol||(banned(r,c)&item[k].q))return false; if(need.add(bill(item[k],r,c)).bound()>(budget-st-item[k].w)*scale)return false;
        Need a=add(row[r],k,c>=ccol),b=add(col[c],k,r>=cr);
        if(violates(row,nr,r,a.u)||violates(col,nc,c,b.u))return false;
        put(r,c,k,a,b);
    }
    return dfs();
 }
};

vector<Part> parts(int n){
 if(!n)return {{}};
 vector<Part> ps;
 for(auto p:parts(n-1)){
    int hi=0;
    for(int x:p)hi=max(hi,x+1);
    for(int j=0;j<=hi;j++){
       p.push_back(j);ps.push_back(p);p.pop_back();
    }
 }
 return ps;
}
int main(int argc,char **argv){
 init();plane=stoul(argv[1]);
 int w=atoi(argv[2]);
 cap=argc>3?atoi(argv[3]):41;
 nrow=cap/10;ncol=cap%10;cr=nrow==3;ccol=ncol==3;
 listsub(plane,0);vector<Layer> data;swap(data,item);
 vector<Layer> v;for(auto l:data)v.push_back(pay(l,!cr,!ccol));
 prices.build(plane,v);
 if(4*prices.sum(plane)>w*scale){cout<<"NONE "<<plane<<" "<<w<<" 0 0 0"<<endl;return 0;}
 for(auto l:data)if(l.w<=w&&Demand{plane,plane,plane,plane}.add(pay(l,!cr,!ccol)).bound()<=(w-l.w)*scale)item.push_back(l);
 sort(item.begin(),item.end(),[](auto a,auto b){return tie(a.w,a.u)<tie(b.w,b.u);});
 for(int k=0;k<int(item.size());k++)for(M z=item[k].u;z;z&=z-1)by[countr_zero(z)].push_back(k);
 vector<vector<int>> mandatory;
 auto pu=metrics(plane);
 for(M m=plane;m;m&=m-1){
    int i=countr_zero(m),n=degree(i,plane);
    if(by[i].empty()){cout<<"NONE "<<plane<<" "<<w<<" 0 0 0"<<endl;return 0;}
    mandatory.push_back(by[i]);
    if(n>3)continue;
    for(M g=(n==2?pu.q:pu.p);g;g&=g-1){
        M s=flag(countr_zero(g));vector<int> opts;
        for(int k:by[i])if(!((n==2?item[k].q:item[k].p)&s))opts.push_back(k);
        if(opts.empty()){cout<<"NONE "<<plane<<" "<<w<<" 0 0 0"<<endl;return 0;}mandatory.push_back(move(opts));
    }
 }
 auto cmp=[](const auto &a,const auto&b){return a.size()!=b.size()?a.size()<b.size():a<b;};
 sort(mandatory.begin(),mandatory.end(),cmp);
 if(mandatory.empty()){cout<<"NO FORCE "<<plane<<endl;return 0;}
 int lim=int(item.size());
 least.assign(lim,lim);
 unordered_map<M,int> ids;
 for(int k:mandatory.front())ids[item[k].u]=k;
 for(auto &g:sym){
   if(image(plane,g)!=plane)continue;
   for(int k=0;k<lim;k++)if(auto p=ids.find(image(item[k].u,g));p!=ids.end())least[k]=min(least[k],p->second);
 }
 vector<vector<int>> starts;
 function<void(vector<int>,int)> branch=[&](vector<int> chosen,int spent){
    if(spent>w)return;
    for(auto &opts:mandatory){
        if(any_of(chosen.begin(),chosen.end(),[&](int k){return binary_search(opts.begin(),opts.end(),k);}))continue;
        if(chosen.empty()||(chosen.size()<5&&opts.size()<=12)){
            for(int k:opts){if(spent+item[k].w>w)break;
                chosen.push_back(k);branch(chosen,spent+item[k].w);chosen.pop_back();}
            return;
        }
        if(spent+item[opts[0]].w>w)return;
        break;
    }
    sort(chosen.begin(),chosen.end());starts.push_back(chosen);
 };
 branch({},0);sort(starts.begin(),starts.end());starts.erase(unique(starts.begin(),starts.end()),starts.end());
 cerr<<"items "<<item.size()<<" start "<<starts.size()<<endl;
 int k=0; long long nodes=0,tries=0;
 for(auto &seed:starts){
 exc=seed;
 floor_rank=lim;
 for(int k:seed)if(ids.count(item[k].u))floor_rank=min(floor_rank,k);
 if(any_of(seed.begin(),seed.end(),[](int k){return least[k]<floor_rank;}))continue;
 auto ps=parts(exc.size()+cr),qs=parts(exc.size()+ccol);
 if(cr)for(auto &p:ps)p.erase(p.begin());
 if(ccol)for(auto &q:qs)q.erase(q.begin());
 for(auto &p:ps)for(auto &q:qs){
    if((nrow==ncol&&q<p)||*max_element(p.begin(),p.end())>=nrow||*max_element(q.begin(),q.end())>=ncol)continue;
    set<pair<int,int>> pairs;
    for(int i=0;i<int(exc.size());i++)pairs.insert({p[i],q[i]});
    if(pairs.size()!=exc.size())continue;
    int idx=k++;
    if(argc>5&&idx%atoi(argv[5])!=atoi(argv[4]))continue;
    Grid grid;bool good=grid.solve(p,q,w);
    if(grid.nodes>1||good){
       cerr<<idx<<" ";for(int z:p)cerr<<z;cerr<<" ";for(int z:q)cerr<<z;
       cerr<<" "<<grid.nodes<<" "<<grid.tries<<" "<<tab.size()<<endl;
    }
    nodes+=grid.nodes;tries+=grid.tries;
    if(good)return 0;
 }
 } cout<<"NONE "<<plane<<" "<<w<<" "<<nodes<<" "<<tries<<" "<<tab.size()<<endl;
}
