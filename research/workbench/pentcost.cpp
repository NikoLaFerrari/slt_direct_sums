#include <bits/stdc++.h>
using namespace std;
using M=uint32_t;
struct Layer{M u,d,t,q;int w;};
vector<Layer> item;
array<int,5> exc;
vector<int> by[16];
using Part=array<int,5>;
unordered_map<M,int> tab;
struct Need {
 M u=0,d=0;
 int cost=0;
};
int cover(M u,M d){
 if(!d)return 0;
 M key=u<<16|d;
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
 int budget;
 bool partial=false;
 int lowr=0,lowc=0;
 void put(int i,int j,int k,Need a,Need b){
    es[n++]={i,j,k};
    x[i][j]=k+1;
    st+=item[k].w;
    nr=max(nr,i+1);nc=max(nc,j+1);
    lowr+=a.cost-row[i].cost;lowc+=b.cost-col[j].cost;
    row[i]=a;col[j]=b;
 }
 void pop(int i,int j,int r,int c,Need a,Need b){
    st-=item[es[--n].k].w;
    x[i][j]=0;
    nr=r;nc=c;
    lowr+=a.cost-row[i].cost;lowc+=b.cost-col[j].cost;
    row[i]=a;col[j]=b;
 }
 bool possible(){
    int cost=budget-st;
    if(max(lowr,lowc)>cost)return false;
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
 struct Choice {int r,c,k;Need a,b;};
 void opts(vector<Choice>&out,int t,int w,bool isrow,int limit=1000000){
    int q=isrow?nc:nr;
    for(int l=0;l<=q;l++){
        int r=isrow?t:l,c=isrow?l:t;
        if(x[r][c])continue;
        if((r==nr&&lowr+2+st>budget)||(c==nc&&lowc+2+st>budget))continue;
        int rem=budget-st-max(lowr-row[r].cost,lowc-col[c].cost);
        if(rem<=0)continue;
        M ban=banned(r,c);
        if(ban==1023)continue;
        for(int k:by[w]){
            auto &o=item[k];
            if(o.w>rem)break;
            if(o.q&ban)continue;
            tries++;
            Need a=add(row[r],k);
            if(a.cost+lowr-row[r].cost+st+o.w>budget)continue;
            Need b=add(col[c],k);
            if(b.cost+lowc-col[c].cost+st+o.w>budget)continue;
            out.push_back({r,c,k,a,b});
            if(int(out.size())>=limit)return;
        }
    }
 }
 bool dfs(){
    nodes++;
    if(!possible())return false;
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
        cur.clear();opts(cur,i,w,rr,fixed?int(cmd.size()):100000);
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
    if(!fixed){
        cout<<"FOUND "<<st<<" cost grid "<<nr<<" "<<nc<<endl;
        for(int i=0;i<nr;i++){for(int j=0;j<nc;j++)cout<<x[i][j]<<" ";cout<<"\n";}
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
    for(int i=0;i<5;i++){
        int r=p[i],c=q[i],k=exc[i];
        if(banned(r,c)&item[k].q)return false;
        put(r,c,k,add(row[r],k),add(col[c],k));
    }
    return dfs();
 }
};
int main(int argc,char **argv){
 ifstream f("pentagon-data.txt");
 M a,b,c,j;int x;
 while(f>>a>>b>>c>>j>>x){
    int id=item.size();item.push_back({a,b,c,j,popcount(j)});
    if(x>=0)exc[x]=id;
    for(M m=a;m;m&=m-1)by[countr_zero(m)].push_back(id);
 }
 int k=0; Part p,q;int w=atoi(argv[1]);
 long long nodes=0,tries=0;
 while(cin>>p[0]>>p[1]>>p[2]>>p[3]>>p[4]>>q[0]>>q[1]>>q[2]>>q[3]>>q[4]){
    int idx=k++;
    if(argc>3&&idx%atoi(argv[3])!=atoi(argv[2]))continue;
    Grid grid;bool good=grid.solve(p,q,w);
    if(grid.nodes>1||good){
       cerr<<idx<<" ";for(int z:p)cerr<<z;cerr<<" ";for(int z:q)cerr<<z;
       cerr<<" "<<grid.nodes<<" "<<grid.tries<<" "<<tab.size()<<endl;
    }
    nodes+=grid.nodes;tries+=grid.tries;
    if(good)return 0;
 }
 cout<<"NONE "<<w<<" "<<nodes<<" "<<tries<<" "<<tab.size()<<endl;
}
