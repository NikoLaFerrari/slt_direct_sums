#include <unordered_set>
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
using word=uint64_t;
struct PairFilter{
    unordered_set<word> opt[8][8];
    word label(int n,msk* a){
        for(int i=1;i<n;i++){
            int p=i;msk x=a[i];
            while(p&&x<a[p-1])a[p]=a[p-1],--p;
            a[p]=x;
        }
        word r=0;
        for(int i=0;i<n;i++)r=r*128+a[i];
        return r;
    }
    void add(int n,int m,msk* a){
        int p[7]={0,1,2,3,4,5,6};
        do{
            msk b[7]={};
            for(int i=0;i<n;i++)for(msk h=a[i];h;h&=h-1)b[i]|=1u<<p[countr_zero(h)];
            opt[n][m].insert(label(n,b));
        }while(next_permutation(p,p+m));
    }
    void init(){
        ifstream file("pairs4.txt");
        int n,m,l;
        while(file>>n>>m>>l){
            msk a[7],b[7]={};
            for(int i=0;i<n;i++){
                file>>a[i];
                for(msk h=a[i];h;h&=h-1)b[countr_zero(h)]|=1u<<i;
            }
            add(n,m,a);add(m,n,b);
        }
    }
} filt;
cnt nov[6][32][32];
struct Blocks{
    msk row[3][50],mrg[32],longs[32];
    int X[32],Y[32],Z[32],h,n,c;
    msk comp[32];
    void init(int m,int b,int k){
        h=n=c=0;
        fill(row[0],row[0]+m*b,0);fill(row[1],row[1]+m*k,0);fill(row[2],row[2]+b*k,0);
    }
    void put(int m,int b,int x,int y,int z){
        msk a=1u<<n;
        row[0][x*b+y]|=a;row[1][x+m*z]|=a;row[2][y+b*z]|=a;
        mrg[n]=0;
        X[n]=x;Y[n]=y;Z[n++]=z;
    }
    void lines(int f,int cnt){
        for(int i=0;i<cnt;i++){
            msk g=row[f][i];
            if(pc(g)==2){mrg[countr_zero(g)]|=g;mrg[31-countl_zero(g)]|=g;}
            else if(g)longs[h++]=g;
        }
    }
    bool check(int m,int b,int k){
        lines(0,m*b);lines(1,m*k);lines(2,b*k);
        msk rest=(1u<<n)-1;
        while(rest){
            msk todo=rest&-rest,s=0;
            while(todo){
                msk old=todo;todo=0;
                s|=old;
                for(;old;old&=old-1)todo|=mrg[countr_zero(old)];
                todo&=~s;
            }
            rest&=~s;
            bool need=false;
            for(int i=0;i<h;i++)if(pc(longs[i]&s)==1){need=true;break;}
            if(!need)return false;
            comp[c++]=s;
        }
        return true;
    }
}bl;
cnt passed[7];
struct FastTest {
    int w[3];
    int *v[3]={bl.X,bl.Y,bl.Z};
    msk slices[3][7];
    int match[3][7];
    msk imp[32];
    int skip;

    bool equate(int t,msk g){
        if(w[t]!=4||pc(g)<2)return true;
        if(pc(g)>2)return false;
        int a=countr_zero(g),b=31-countl_zero(g);
        if((match[t][a]&&match[t][a]!=b+1)||(match[t][b]&&match[t][b]!=a+1))return false;
        match[t][a]=b+1;match[t][b]=a+1;
        return true;
    }
    bool requirements(int a,int b,msk g){
        for(int i=0;i<w[a];i++){
            msk e=slices[a][i]&g;
            if(pc(e)<2)continue;
            int first=countr_zero(e);
            msk u=1u<<v[b][first];
            for(e&=e-1;e;e&=e-1)u|=1u<<v[b][countr_zero(e)];
            if(pc(u)<2)continue;
            for(int j=0;j<i;j++){
                msk f=slices[a][j]&g;
                if(pc(f)<2)continue;
                msk x=0;
                for(;f;f&=f-1)x|=1u<<v[b][countr_zero(f)];
                if(pc(u&x)>=2&&(!equate(a,1u<<i|1u<<j)||!equate(b,u&x)))return false;
            }
        }
        return true;
    }
    bool basic(int m,int b,int k){
        w[0]=m;w[1]=b;w[2]=k;
        for(auto &a:slices)fill(a,a+7,0);
        for(auto &a:match)fill(a,a+7,0);
        for(int i=0;i<bl.n;i++)for(int t=0;t<3;t++)slices[t][v[t][i]]|=1u<<i;
        for(int t=0;t<3;t++)if(w[t]==4){
            msk line[4]={};
            for(int i=0;i<w[t];i++){
                for(msk z=slices[t][i];z;z&=z-1){
                    int j=countr_zero(z);
                    auto g=t==0?bl.row[2][bl.Y[j]+b*bl.Z[j]]:t==1?bl.row[1][bl.X[j]+m*bl.Z[j]]:bl.row[0][bl.X[j]*b+bl.Y[j]];
                    line[i]|=g;
                }
                for(int l=0;l<i;l++)if(!(line[i]&slices[t][l]))return false;
            }
            for(int s=0;s<3;s++)if(s!=t){
                for(int i=0;i<w[s];i++){
                    msk g=slices[s][i],p=0;
                    for(;g;g&=g-1)p|=1u<<v[t][countr_zero(g)];
                    if(pc(p)==2&&!equate(t,p))return false;
                }
            }
        }
        return true;
    }
    bool rect(){
        for(int t=0;t<bl.c;t++){
            msk g=bl.comp[t];
            if(pc(g)<4)continue; // n>=20, so 4 cells already cost enough
            if(!requirements(0,1,g)||!requirements(0,2,g)||!requirements(1,2,g))return false;
        }
        return true;
    }
    bool closure(){
        msk all=(1u<<bl.n)-1;
        for(int j=0;j<bl.c;j++)imp[j]=0;
        for(int j=0;j<bl.c;j++){
            // which cells disappear if block j is absent?
            msk remain=all^bl.comp[j],old;
            do{
                old=remain;
                for(int i=0;i<bl.h;i++){
                    msk g=remain&bl.longs[i];
                    if(pc(g)==1){
                        for(int t=0;t<bl.c;t++)if(bl.comp[t]&g){remain^=bl.comp[t];break;}
                    }
                }
            }while(old!=remain);
            for(int t=0;t<bl.c;t++)if(!(remain&bl.comp[t]))imp[t]|=bl.comp[j];
        }
        for(int t=0;t<bl.c;t++){
            msk g=imp[t];
            if(pc(g)>=4&&g!=bl.comp[t]&&(!requirements(0,1,g)||!requirements(0,2,g)||!requirements(1,2,g)))return false;
            if(pc(g)<8)continue;
            bool need=false;
            for(int i=0;i<bl.h;i++)if(pc(bl.longs[i]&g)==1){need=true;break;}
            if(!need)return false;
        }
        return true;
    }
}test;


struct Table{
    msk b[2][7];
    bool equal(int t,msk set)const{return (b[t][countr_zero(set)]&set)==set;}
    msk alone(msk set)const{ // side holding all labels constant
        if(!set||pc(set)==1)return 3;
        return equal(0,set)|(equal(1,set)<<1);
    }
    bool covered(msk p,msk g)const{
        for(int t=0;t<2;t++)for(msk h=g;h;h&=h-1){
            auto a=countr_zero(h);
            if(b[t][a]>>p&1)continue;
            msk left=g&~b[t][a];
            if(!left||(equal(1-t,left)&&!(b[1-t][countr_zero(left)]>>p&1)))return true;
        }
        return false;
    }
};
constexpr int WP=3600;
struct Axis{
    vector<Table> tab;
    vector<vector<word>> col,unco;
    vector<word> full;
    int q,sz;
    void rec(int i,int q,Table a){
        if(i==q){
            for(int t=0;t<2;t++){
                msk mx=0;
                for(int r=0;r<q;r++)mx|=(1u<<pc(a.b[t][r]));
                if(mx==(1u<<1)||(mx>>(q-1)))return;
            }
            int h=0;
            for(int r=0;r<q;r++)if(a.covered(r,((1u<<q)-1)^(1u<<r)))h++;
            if(q+2*h<8)tab.push_back(a);
            return;
        }
        for(int f=0;f<=i;f++){
            msk x=f<i?a.b[0][f]:0;
            if(x&&countr_zero(x)!=f)continue;
            for(int g=0;g<=i;g++){
                msk y=g<i?a.b[1][g]:0;
                if((y&&countr_zero(y)!=g)||(x&y))continue;
                Table c=a;
                msk us[2]={x|1u<<i,y|1u<<i};
                for(int t=0;t<2;t++)for(msk z=us[t];z;z&=z-1)c.b[t][countr_zero(z)]=us[t];
                rec(i+1,q,c);
            }
        }
    }
    void init(int w){
        q=w;
        rec(0,q,Table{});
        sz=((int)tab.size()+63)/64;assert(sz<=WP);
        full.assign(sz,~0ull);
        if(tab.size()%64)full.back()=(1ull<<(tab.size()%64))-1;
        col.resize(1u<<q);
        unco.resize(q<<q);
    }
    const vector<word>& align(msk a){
        auto &d=col[a];
        if(d.empty()){
            d.resize(sz);
            for(size_t i=0;i<tab.size();i++)if(tab[i].alone(a))d[i>>6]|=1ull<<(i&63);
        }
        return d;
    }
    const vector<word>& uncovered(int p,msk a){
        auto &d=unco[(p<<q)|a];
        if(d.empty()){
            d.resize(sz);
            for(size_t i=0;i<tab.size();i++)if(!tab[i].covered(p,a))d[i>>6]|=1ull<<(i&63);
        }
        return d;
    }
}axes[8];
struct Var{
    Axis* ax;
    int q;
    word mask[WP],trim[WP];
    vector<int> dom;
    msk alt[7],row[7],uniq[7];
    int h[7];
    void init(int w){
        q=w;ax=axes+w;
        for(int i=0;i<ax->sz;i++)mask[i]=ax->full[i],trim[i]=0;
    }
    bool align(msk a){
        if(pc(a)<=1)return true;
        auto& b=ax->align(a);
        word u=0;
        for(int i=0;i<ax->sz;i++)u|=mask[i]&=b[i];
        return u;
    }
    bool cost(int p,msk a,int count){
        alt[p]=a;h[p]=count;
        if(q==4)return pc(a)==3;
        auto& b=ax->uncovered(p,a);
        word u=0;
        if(q>=6||count+32-bl.n<=12){
            for(int j=0;j<ax->sz;j++)u|=mask[j]&=b[j];
        }else for(int j=0;j<ax->sz;j++){
            u|=mask[j]&=(b[j]|~trim[j]);trim[j]|=~b[j];
        }
        return u;
    }
    void finish(){
        dom.clear();
        for(int j=0;j<ax->sz;j++)for(word v=mask[j];v;v&=v-1)dom.push_back((j<<6)+countr_zero(v));
    }
}var4[3];
struct Rule{
    int a,b;
    msk s,t;
    bool valid(Table const&x,Table const&y) const {return x.alone(s)&y.alone(t);}
};
int nr;
Rule rules[64];
inline msk makeview(int d,msk w){
    msk x=0;
    for(;w;w&=w-1)x|=1u<<test.v[d][countr_zero(w)];
    return x;
}
bool paires(int a,int b){
    auto &x=var4[a],&y=var4[b];
    msk g[7],h[7],base[7];
    for(int i=0;i<x.q;i++){
        base[i]=g[i]=makeview(b,test.slices[a][i]);if(pc(g[i])==2&&!y.align(g[i]))return false;
    }
    for(int j=0;j<y.q;j++){
        h[j]=makeview(a,test.slices[b][j]);if(pc(h[j])==2&&!x.align(h[j]))return false;
    }
    for(int i=0;i<x.q;i++)while(base[i]){
        msk start=1u<<i,end=base[i]&-base[i],old=0;
        while(1){
            msk sa=start,sb=end;
            for(msk z=start;z;z&=z-1){
                msk d=g[countr_zero(z)];
                if(pc(d)==2)end|=d;
            }
            for(msk z=end;z;z&=z-1){
                msk d=h[countr_zero(z)];
                if(pc(d)==2)start|=d;
            }
            if(start==sa&&end==sb)break;
        }
        for(msk z=start;z;z&=z-1)base[countr_zero(z)]&=~end;
        if(pc(start)>1&&pc(end)>1){
            if(!x.align(start)||!y.align(end))return false;
            rules[nr++]={a,b,start,end};
        }
    }
    return true;
}
bool rect4(int a,int b,msk H){
    msk v[7]={};
    for(msk d=H;d;d&=d-1){
        int u=countr_zero(d);
        v[test.v[a][u]]|=1u<<test.v[b][u];
    }
    for(int i=0;i<test.w[a];i++)if(pc(v[i])>1){
        for(int j=0;j<i;j++){
            msk u=v[i]&v[j];
            if(pc(u)>=2&&(!var4[a].align(1u<<i|1u<<j)||!var4[b].align(u)))return false;
        }
    }
    return true;
}
bool filter(){
    nr=0;
    int m=test.w[0],b=test.w[1];
    for(int i=0;i<3;i++){
        auto &v=var4[i];
        v.init(test.w[i]);
        for(int j=0;j<v.q;j++){
            msk opt=0;
            for(msk z=test.slices[i][j];z;z&=z-1){
                int e=countr_zero(z);
                auto w=i==0?bl.row[2][bl.Y[e]+b*bl.Z[e]]:i==1?bl.row[1][bl.X[e]+m*bl.Z[e]]:bl.row[0][bl.X[e]*b+bl.Y[e]];
                opt|=w;
            }
            v.row[j]=opt;
            if(!v.cost(j,makeview(i,opt)^(1u<<j),pc(test.slices[i][j])))return false;
        }
    }
    if(!paires(0,1)||!paires(0,2)||!paires(1,2))return false;
    for(int t=0;t<bl.c;t++){
        msk z=test.imp[t];
        if(pc(z)>=4&&(!rect4(0,1,z)||!rect4(0,2,z)||!rect4(1,2,z)))return false;
    }
    for(int i=0;i<3;i++)var4[i].finish();
    return true;
}
struct Full{
    const Table *tab[3];
    int np;msk big[32],cols[32][3];
    int graph[32][3];
    int allow[3][7];
    msk joins[3][32];
    int spike[3][7];
    void prep(){
        np=0;
        for(int i=0;i<bl.c;i++){
            msk u=test.imp[i];
            if(pc(u)<4)continue;
            bool largest=true;
            for(int j=0;j<bl.c;j++)if(i!=j&&(u&test.imp[j])==u&&(u!=test.imp[j]||i<j))largest=false;
            if(!largest)continue;
            big[np]=u;
            for(int h=0;h<3;h++)cols[np][h]=makeview(h,u);
            np++;
        }
        int m=test.w[0],n=test.w[1];
        for(int i=0;i<3;i++){
            for(int j=0;j<test.w[i];j++){
                msk g=test.slices[i][j];
                int x=(i+1)%3,y=(i+2)%3;
                spike[i][j]=(pc(makeview(x,g))>=4||pc(makeview(y,g))>=4)?48:43;
                for(;g;g&=g-1){
                    int w=countr_zero(g);
                    auto h=i==0?bl.row[2][bl.Y[w]+n*bl.Z[w]]:i==1?bl.row[1][bl.X[w]+m*bl.Z[w]]:bl.row[0][bl.X[w]*n+bl.Y[w]];
                    joins[i][w]=makeview(i,h)^(1u<<j);
                }
            }
        }
    }
    bool forest(int x,int y,int t,msk c)const{
        msk a[7]={};
        for(;c;c&=c-1){
            int i=countr_zero(c);
            a[countr_zero(tab[x]->b[t][test.v[x][i]])]|=1u<<countr_zero(tab[y]->b[t][test.v[y][i]]);
        }
        // Union-find by row neighborhoods. Detect a cycle when merging previously joined columns.
        msk own[7]={};
        for(int i=0;i<test.w[x];i++)if(pc(a[i])>=2){
            msk comp=a[i];
            for(msk z=a[i];z;z&=z-1){
                auto h=own[countr_zero(z)];
                if(pc(h&a[i])>=2)return false;
                comp|=h;
            }
            for(msk z=comp;z;z&=z-1)own[countr_zero(z)]=comp;
        }
        return true;
    }
    bool ranks()const{
        for(int j=0;j<np;j++){
            if(tab[0]->alone(cols[j][0])&tab[1]->alone(cols[j][1])&tab[2]->alone(cols[j][2]))continue;
            for(int i=0;i<3;i++)if(pc(cols[j][i])>=2)for(int k=0;k<i;k++)if(pc(cols[j][k])>=2)
                for(int t=0;t<2;t++)if(!forest(i,k,t,big[j]))return false;
        }
        return true;
    }
    bool paired()const{
        for(int j=0;j<nr;j++)if(!rules[j].valid(*tab[rules[j].a],*tab[rules[j].b]))return false;
        return true;
    }
    inline bool robust(int i,int p,int t,msk a)const{
        return a&&((tab[i]->b[t][p]&a)||!tab[i]->equal(t,a));
    }
    msk peel(int i,msk g)const{
        msk old;
        int j=(i+1)%3,k=(i+2)%3;
        do{
            old=g;
            for(msk v=g;v;v&=v-1){
                int w=countr_zero(v);
                if(pc(g&test.slices[j][test.v[j][w]])<2||pc(g&test.slices[k][test.v[k][w]])<2)
                    g&=~(1u<<w);
            }
        }while(old!=g);
        return g;
    }
    int feasible(int i,int p)const{
        if(tab[i]->covered(p,var4[i].alt[p]))return 48;
        int j=(i+1)%3,k=(i+2)%3;
        msk g=test.slices[i][p],old;
        do{
            old=g;
            for(int t=0;t<2;t++){
                msk rest=g;
                msk need=((1u<<test.w[i])-1)&~tab[i]->b[t][p];
                while(rest){
                    int v=countr_zero(rest);
                    msk others=rest,ctx=0,alt=0;
                    while(others){
                        int e=countr_zero(others);others&=others-1;
                        if((tab[j]->b[t][test.v[j][v]]>>test.v[j][e]&1)&&
                           (tab[k]->b[t][test.v[k][v]]>>test.v[k][e]&1)){
                            ctx|=1u<<e;alt|=joins[i][e];
                        }
                    }
                    rest^=ctx;
                    if(!robust(i,p,1-t,alt)){g^=ctx;continue;}
                    for(msk u=need;u;){
                        auto f=tab[i]->b[t][countr_zero(u)];
                        u&=~f;
                        if(robust(i,p,1-t,alt&~f))need&=~f;
                    }
                }
                if(need||!g)return spike[i][p];
            }
            if(old!=g)g=peel(i,g);
        }while(old!=g);
        return 0;
    }
    bool transfer()const{
        for(int i=0;i<3;i++){
            int cap=128-4*bl.n;
            for(int p=0;p<test.w[i];p++){
                int price=4*var4[i].h[p];
                if(price>=48)continue;
                int a=feasible(i,p);
                cap-=max(0,a-price);
                if(cap<=0)return false;
            }
        }
        return true;
    }
    bool search(cnt *d) {
        prep();
        int flags=0;
        for(int a:var4[0].dom){
            tab[0]=&var4[0].ax->tab[a];
            for(int b:var4[1].dom){
                tab[1]=&var4[1].ax->tab[b];
                for(int c:var4[2].dom){
                    tab[2]=&var4[2].ax->tab[c];
                    if(!paired())continue;
                    if(flags<1)flags=1,d[4]++;
                    if(!ranks())continue;
                    if(flags<2)flags=2,d[5]++;
                    if(!transfer())continue;
                    d[6]++;
                    for(int i=0;i<3;i++)for(int t=0;t<2;t++){
                        cout<<' ';for(int x=0;x<test.w[i];x++)cout<<countr_zero(tab[i]->b[t][x]);
                    }cout<<'\n';
                }
            }
        }
        return false;
    }
} full4;

cnt distr[800][10];
using clk=chrono::steady_clock;
ofstream nextbin("v4spare.dat",ios::binary);
int main(int argc,char**argv){
    for(int q=4;q<=7;q++){
        axes[q].init(q);cerr<<q<<" tables "<<axes[q].tab.size()<<endl;
    }
    ifstream in("fourto3.dat",ios::binary);
    auto t0=clk::now();
    unsigned short buf[64];
    cnt tr=0;
    while(in.read((char*)buf,8)){
        int m=buf[0],n=buf[1],k=buf[2],s=buf[3],type=100*m+10*n+k;
        in.read((char*)(buf+4),s*2);
        if(argc>1&&type!=atoi(argv[1]))continue;
        if(argc>2&&s!=atoi(argv[2]))continue;
        auto& d=distr[type];
        d[0]++;tr++;
        bl.init(m,n,k);
        for(int i=0;i<s;i++){
            int t=buf[4+i];
            bl.put(m,n,t%m,t/m%n,t/m/n);
        }
        if(!bl.check(m,n,k)||!test.basic(m,n,k)||!test.closure())abort();
        if(!filter())continue;
        d[1]++;
        cnt num=1;
        for(auto&v:var4)num*=v.dom.size();
        d[2]+=num;d[3]=max(num,d[3]);
        cout<<"* "<<tr-1<<"\n";if(!full4.search(d))continue;
        nov[0][s][bl.c]++;
        nextbin.write((char*)buf,(s+4)*2);
    }
    cout<<"!"<<endl;for(int i=0;i<800;i++)if(distr[i][0]){
        cout<<i;
        for(cnt x:distr[i])cout<<' '<<x;
        cout<<endl;
    }
    for(int i=1;i<=31;i++){cerr<<"size "<<i;for(int j=1;j<=31;j++)if(nov[0][i][j])cerr<<" "<<j<<":"<<nov[0][i][j];cerr<<endl;}
    cerr<<"seconds "<<chrono::duration<double>(clk::now()-t0).count()<<endl;
}
