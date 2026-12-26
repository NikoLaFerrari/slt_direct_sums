#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <fstream>
#include <cstdio>
#include <map>
#include <set>
#include <vector>
#include <iostream>
using namespace std;
using msk=unsigned;
using cnt=long long;
constexpr int U=1<<15;
inline int pc(msk a){return popcount(a);}
struct layer{
    msk mask, x,y;
    int r,a,b;
    bool operator<(layer const& other)const{return make_pair(r,mask)<make_pair(other.r,other.mask);}
};
struct Pair{
    int m,n,l;
    vector<int> va,vb;
    vector<layer> layers;
    vector<int> lists[U];
    vector<msk> incx,incy;
    template<class T> void clear(T& z,int n){z.clear();z.resize(n);}
    int rnot[U];
    bool read(istream& file){
        if(!(file>>m>>n>>l))return false;
        layers.clear();va.clear();vb.clear();
        clear(incx,m);clear(incy,n);
        for(int i=0;i<m;i++){
            int t;file>>t;
            for(int j=0;j<n;j++)if(t>>j&1){
                incx[i]|=1u<<va.size();incy[j]|=1u<<va.size();
                va.push_back(i);vb.push_back(j);
            }
        }
        assert((int)va.size()==l);
        return true;
    }
    void prepare(int k){
        layers.clear();
        int cap=min(l,31-4*(k-1));
        for(int i=0;i<1<<l;i++)lists[i].clear(),rnot[i]=0;
        for(msk mask=1;mask<(1u<<l);mask++){
            if(pc(mask)<4||pc(mask)>cap)continue;
            int cc=pc(mask);
            msk x=0,y=0;
            bool ok=true;
            for(int i=0;i<m;i++){
                msk g=mask&incx[i];if(pc(g)==1){ok=false;break;}if(g)x|=1u<<i;
            }
            if(!ok||cc-2*pc(x)>31-2*l)continue;
            for(int j=0;j<n;j++){
                msk g=mask&incy[j];if(pc(g)==1){ok=false;break;}if(g)y|=1u<<j;
            }
            if(!ok||cc-2*pc(y)>31-2*l)continue;
            layers.push_back({mask,x,y,cc,cc-2*pc(x),cc-2*pc(y)});
        }
        sort(layers.begin(),layers.end());
        for(int i=0;i<(int)layers.size();i++){
            auto z=layers[i].mask;
            for(msk h=z;;h=(h-1)&z){
                lists[h].push_back(i);
                if(!h)break;
            }
            rnot[z]=i+1;
        }
    }
    int order[8],k;
    cnt hits=0,visited=0;
    cnt total[32]={};
    void found(int s){
        ++hits;total[s]++;
    }
    void pick(int left,int start,msk absent,msk once,int cost,int excess,int f1,int f2){
        ++visited;
        if(left==1){
            if(absent||pc(once)>31-cost)return;
            int mini=max(l*2+f1-cost,l*2+f2-cost);
            const auto &h=lists[once];
            for(auto it=lower_bound(h.begin(),h.end(),start);it!=h.end();++it){
                int j=*it; auto v=layers[j];
                if(v.r+cost>31)break;
                if(v.r-v.a+cost-f1<2*l||v.r-v.b+cost-f2<2*l)continue;
                order[k-1]=j;
                found(cost+v.r);
            }
            return;
        }
        msk req=left==2?absent:0;
        int cap=min((31-cost)/left,pc(absent|once)+31-excess-2*l);
        auto &h=lists[req];
        for(auto it=lower_bound(h.begin(),h.end(),start);it!=h.end();++it){
            int j=*it;auto v=layers[j];
            if(v.r>cap)break;
            int e=excess+pc(v.mask&~(absent|once));
            int a=f1+v.a,b=f2+v.b;
            if(2*l+max({a,b,e})>=32)continue;
            msk missing=absent&~v.mask;
            if(left==2&&missing)continue;
            msk one=(once&~v.mask)|(absent&v.mask);
            order[k-left]=j;
            pick(left-1,j,missing,one,cost+v.r,e,a,b);
        }
    }
    cnt go(int q){
        k=q;hits=visited=0;
        fill(total,total+32,0);
        prepare(k);
        if(!layers.empty())pick(k,0,(1u<<l)-1,0,0,0,0,0);
        return hits;
    }
};
Pair p;
using clk=chrono::steady_clock;
int main(int argc,char**argv){
    ifstream in("pairs4.txt");
    int id=0;
    auto t0=clk::now();
    for(;p.read(in);++id){
        if(argc>1&&p.m!=atoi(argv[1]))continue;
        if(argc>2&&p.n!=atoi(argv[2]))continue;
        for(int k=4;k<=7;k++){
            if(argc>3&&k!=atoi(argv[3]))continue;
            if(argc>4&&p.l!=atoi(argv[4]))continue;
            auto ts=clk::now();
            cnt r=p.go(k);
            cout<<p.m<<p.n<<k<<' '<<id<<' '<<p.l<<' '<<p.layers.size()<<' '<<r<<' '<<p.visited<<' '<<chrono::duration<double>(clk::now()-ts).count();
            for(int i=20;i<=31;i++)cout<<' '<<p.total[i];
            cout<<endl;
        }
    }
    cerr<<"seconds "<<chrono::duration<double>(clk::now()-t0).count()<<endl;
}
