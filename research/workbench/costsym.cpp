#include <cassert>
#include <bits/stdc++.h>
using namespace std;
using M=uint32_t;
struct Layer{M u,d,t,q;int w;};
#include "dual.hpp"
vector<Layer> item;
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
    auto [x,y,t,q,c]=item[k];
    if(c>=best)break;
    M e=(d&~x)|(y&~u);
    int val=c+cover(u|x,e);
    best=min(best,val);
    if(best==1)break;
 }
 return tab[key]=best;
}
Need add(Need s,int k){
 auto &l=item[k];
 s.d=(s.d&~l.u)|(l.d&~s.u);s.u|=l.u;
 s.cost=cover(s.u,s.d);
 return s;
}
constexpr int N=32;
struct Edge{int r,c,k;};
struct Grid{
 int nr=0,nc=0,n=0,st=0;
 Need row[N]{},col[N]{};
 Edge es[N];
 int x[N][N]{};
 long long nodes=0,tries=0;
 int budget;Demand need{plane,plane,plane,plane},saveD[45];
 bool partial=false;
 int lowr=0,lowc=0;
 void put(int i,int j,int k,Need a,Need b){
    saveD[n]=need;need=need.add(item[k]);es[n++]={i,j,k};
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
    reach[r]=1023;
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
    for(auto g:triples){
        if(!triple_shattered(add,g))continue;
        for(int i=0;i<n;i++)if(i!=pos&&triple_shattered(rs[i].u,g))return true;
    }
    return false;
 }
 struct Choice {int r,c,k;Need a,b;};
 void opts(vector<Choice>&out,int t,int w,bool isrow,int limit=INT_MAX){
    int q=isrow?nc:nr;
    for(int l=0;l<=q;l++){
        int r=isrow?t:l,c=isrow?l:t;
        if(r>=3||c>=3||x[r][c])continue;
        if((r==nr&&lowr+2+st>budget)||(c==nc&&lowc+2+st>budget))continue;
        int rem=budget-st-max(lowr-row[r].cost,lowc-col[c].cost);
        if(rem<=0)continue;
        
        int rc=0,cc=0;for(int z=0;z<3;z++){rc+=x[r][z]!=0;cc+=x[z][c]!=0;}
        M ban=banned(r,c);
        if(ban==1023)continue;
        for(int k:by[w]){
            auto &o=item[k];
            if(o.w>rem)break;if(least[k]<floor_rank)continue;
            if(o.q&ban)continue;
            
            if(rc==2&&((row[r].d&~o.u)||(o.d&~row[r].u)))continue;
            if(cc==2&&((col[c].d&~o.u)||(o.d&~col[c].u)))continue;
            tries++;if(need.add(o).bound()>(budget-st-o.w)*scale)continue;
            Need a=add(row[r],k);
            if(a.cost+lowr-row[r].cost+st+o.w>budget)continue;
            Need b=add(col[c],k);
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
    if(!possible())return false;
    if(n>=8){
       if(n==9&&need.u1)return false;
       // With one edge left, its maximum useful contribution at a word
       // of degree at most 3 or 2 in U is only two or one, respectively.
       for(M g=need.u2;g;g&=g-1){int w=countr_zero(g);int d=0;
         for(int z=0;z<5;z++)d+=(plane>>(w^(1<<z)))&1;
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
        if(r>=3||c>=3||(banned(r,c)&item[k].q))return false; if(need.add(item[k]).bound()>(budget-st-item[k].w)*scale)return false;
        Need a=add(row[r],k),b=add(col[c],k);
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
 plane=stoul(argv[1]);
 int w=atoi(argv[2]);
 vector<Layer> data;
 for(M g=1;g<32;g++)if(popcount(g)==3&&triple_shattered(plane,g))triples.push_back(g);
 for(M s=plane;s;s=(s-1)&plane){
    M d=0,t=0;bool ok=true;
    for(M m=s;m;m&=m-1){
        int i=countr_zero(m),n=0;
        for(int j=0;j<5;j++)n+=(s>>(i^(1<<j)))&1;
        if(n<2){ok=false;break;}
        if(n==2)d|=1u<<i;
        if(n==3)t|=1u<<i;
    }
    if(!ok)continue;
    int j=0;M q=0;
    for(M g=1;g<32;g++)if(popcount(g)==2){
        M a=0;for(M m=s;m;m&=m-1)a|=1u<<(countr_zero(m)&g);
        if(popcount(a)==4)q|=1u<<j;
        ++j;
    }
    assert(q);
    data.push_back({s,d,t,q,popcount(q)});
 }
 sort(data.begin(),data.end(),[](auto a,auto b){return tie(a.w,a.u)<tie(b.w,b.u);});
 prices.build(plane,data);
 cerr<<"lp "<<4.0*prices.sum(plane)/scale<<" layers "<<data.size()<<endl;
 if(4*prices.sum(plane)>w*scale){cout<<"NONE "<<plane<<" "<<w<<" 0 0 0"<<endl;return 0;}
 for(auto l:data)if(l.w<=w&&Demand{plane,plane,plane,plane}.add(l).bound()<=(w-l.w)*scale)item.push_back(l);
 
 for(int k=0;k<int(item.size());k++)for(M z=item[k].u;z;z&=z-1)by[countr_zero(z)].push_back(k);
 vector<vector<int>> mandatory;
 for(M m=plane;m;m&=m-1){
    int i=countr_zero(m),n=0;
    for(int j=0;j<5;j++)n+=(plane>>(i^(1<<j)))&1;
    if(n>3){if(by[i].empty()){cout<<"NONE "<<plane<<" "<<w<<" 0 0 0"<<endl;return 0;}mandatory.push_back(by[i]);continue;}
    for(M g=1;g<32;g++)if(popcount(g)==n){
        vector<int> opts;
        for(int k:by[i]){
            M z=0;for(M s=item[k].u;s;s&=s-1)z|=1u<<(countr_zero(s)&g);
            if(popcount(z)!=1<<n)opts.push_back(k);
        }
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
 array<int,5> per={0,1,2,3,4};
 do{
   for(int a=0;a<32;a++){
     int table[32];
     for(int i=0;i<32;i++){int w=a;for(int j=0;j<5;j++)if(i>>j&1)w^=1<<per[j];table[i]=w;}
     auto image=[&](M x){M res=0;for(;x;x&=x-1)res|=1u<<table[countr_zero(x)];return res;};
     if(image(plane)!=plane)continue;
     for(int k=0;k<lim;k++)if(auto p=ids.find(image(item[k].u));p!=ids.end())least[k]=min(least[k],p->second);
   }
 }while(next_permutation(per.begin(),per.end()));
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
 auto ps=parts(exc.size());
 for(auto &p:ps)for(auto &q:ps){
    if(q<p||*max_element(p.begin(),p.end())>=3||*max_element(q.begin(),q.end())>=3)continue;
    set<pair<int,int>> pairs;
    for(int i=0;i<int(exc.size());i++)pairs.insert({p[i],q[i]});
    if(pairs.size()!=exc.size())continue;
    int idx=k++;
    if(argc>4&&idx%atoi(argv[4])!=atoi(argv[3]))continue;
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
