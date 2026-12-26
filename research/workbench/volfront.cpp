// Exact three-position enumeration for volume_four.tex.
// Python supplies the pair representatives and checks the parity lifts.
// Compile with a C++20 compiler. See volume_four.py for the full check.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;

using Mask=uint32_t;
using Bits=uint64_t;
using Count=uint64_t;
int card(Mask a){return popcount(a);}
int first(Mask a){assert(a);return countr_zero(a);}
Mask bit(int i){return Mask(1)<<i;}
Mask low(int n){return bit(n)-1;}

// A table is a pair of partitions. part[s][p] is the class of p in side s.
struct Table {
    Mask part[2][7];
    bool constant(int s,Mask r) const {return !r||!(r&~part[s][first(r)]);}
    // The returned bits indicate the sides constant on r.
    Mask sides(Mask r) const {return constant(0,r)|(constant(1,r)<<1);}
    // Can alternatives r be covered by one other first and one other second label?
    bool covered(int p,Mask r) const {
        for(int s=0;s<2;s++)for(Mask h=r;h;h&=h-1){
            auto a=part[s][first(h)];
            if(a&bit(p))continue;
            Mask d=r&~a;
            if(!d||(constant(1-s,d)&&!(part[1-s][p]&d)))return true;
        }
        return false;
    }
};
using Set=vector<Bits>;
struct Alphabet{
    int q;
    vector<Table> tables;
    Set all;
    vector<Set> same,open;
    void enumerate(int i,Table a){
        if(i==q){
            for(auto &side:a.part){
                int max_size=0;
                for(int r=0;r<q;r++)max_size=max(max_size,card(side[r]));
                if(max_size==1||max_size>=q-1)return;
            }
            int covered=0;
            for(int r=0;r<q;r++)covered+=a.covered(r,low(q)^bit(r));
            if(q+2*covered<8)tables.push_back(a);
            return;
        }
        // Choose an existing class by its least member or create a new class.
        for(int f=0;f<=i;f++)for(int g=0;g<=i;g++){
            Mask x=f<i?a.part[0][f]:0,y=g<i?a.part[1][g]:0;
            if((x&&first(x)!=f)||(y&&first(y)!=g)||(x&y))continue;
            Table b=a;
            Mask next[2]={x|bit(i),y|bit(i)};
            for(int s=0;s<2;s++)for(Mask v=next[s];v;v&=v-1)b.part[s][first(v)]=next[s];
            enumerate(i+1,b);
        }
    }
    void init(int width){
        q=width;
        enumerate(0,Table{});
        all.assign((tables.size()+63)/64,~Bits(0));
        if(tables.size()%64)all.back()=(Bits(1)<<(tables.size()%64))-1;
        same.resize(bit(q));open.resize(q<<q);
    }
    // Cache the sets of tables satisfying each one-axis condition.
    const Set& collinear(Mask r){
        auto &v=same[r];
        if(v.empty()){
            v.resize(all.size());
            for(size_t i=0;i<tables.size();i++)if(tables[i].sides(r))v[i/64]|=Bits(1)<<(i%64);
        }
        return v;
    }
    const Set& uncovered(int p,Mask r){
        auto &v=open[(p<<q)|r];
        if(v.empty()){
            v.resize(all.size());
            for(size_t i=0;i<tables.size();i++)if(!tables[i].covered(p,r))v[i/64]|=Bits(1)<<(i%64);
        }
        return v;
    }
} alph[8];

struct Domain{
    Alphabet* a;
    Set keep,previous;
    vector<const Table*> options;
    void init(int q){a=&alph[q];keep=a->all;previous.assign(keep.size(),0);}
    // With twice=true we exclude a second covered symbol at the same axis.
    bool restrict_to(const Set& good,bool twice=false){
        Bits u=0;
        for(size_t i=0;i<keep.size();i++){
            keep[i]&=twice?(good[i]|~previous[i]):good[i];
            if(twice)previous[i]|=~good[i];
            u|=keep[i];
        }
        return u!=0;
    }
    bool impose(Mask r){return card(r)<=1||restrict_to(a->collinear(r));}
    void finish(){
        options.clear();
        for(size_t i=0;i<keep.size();i++)for(Bits v=keep[i];v;v&=v-1)options.push_back(&a->tables[64*i+countr_zero(v)]);
    }
};
struct Rule {int x,y;Mask a,b;};
Count candidates,compatible,blocked,filtered,assigned;
Count projections,solutions;
struct Triple{
    int w[3],n,x[3][31];
    Mask level[3][7],line[3][49],along[3][31],other[3][31];
    Mask block[31],large[31],long_lines[31];
    int nb,nl,nd;
    Domain dom[3];
    vector<Rule> rules;
    const Table *tab[3];
    Mask alternatives[3][7];
    int non_even[3][7];
    void init(int a,int b,int c){
        n=nb=nl=nd=0;
        w[0]=a;w[1]=b;w[2]=c;
        for(auto& row:level)fill(row,row+7,0);
        for(auto& row:line)fill(row,row+49,0);
    }
    void add(int a,int b,int c){
        x[0][n]=a;x[1][n]=b;x[2][n]=c;
        for(int i=0;i<3;i++){
            int j=(i+1)%3,k=(i+2)%3;
            level[i][x[i][n]]|=bit(n);
            line[i][x[j][n]+w[j]*x[k][n]]|=bit(n);
        }
        ++n;
    }
    Mask view(int i,Mask cells) const {
        Mask r=0;
        for(;cells;cells&=cells-1)r|=bit(x[i][first(cells)]);
        return r;
    }
    bool cube(Mask cells) const {
        // This is applied only to unions of blocks.
        for(int h=0;h<nl;h++)if(card(cells&long_lines[h])==1)return false;
        return true;
    }
    bool components(){
        Mask graph[31]={};
        for(int i=0;i<3;i++){
            const int count=w[(i+1)%3]*w[(i+2)%3];
            for(int j=0;j<count;j++){
                Mask r=line[i][j];if(!r)continue;
                assert(card(r)>=2);
                if(card(r)==2){
                    for(Mask u=r;u;u&=u-1)graph[first(u)]|=r;
                }else{assert(nl<31);long_lines[nl++]=r;}
                for(Mask u=r;u;u&=u-1)along[i][first(u)]=r;
            }
        }
        Mask rest=low(n);
        while(rest){
            Mask todo=rest&-rest,b=0;
            while(todo){
                int u=first(todo);
                b|=bit(u);
                todo=(todo|graph[u])&~b;
            }
            if(cube(b))return false;
            rest&=~b;
            block[nb++]=b;
        }
        return true;
    }
    // Compute which blocks must be present at every completion of a given block.
    bool implications(){
        Mask forced[31]={};
        for(int j=0;j<nb;j++){
            Mask g=low(n)^block[j],old;
            do{
                old=g;
                for(int h=0;h<nl;h++){
                    Mask r=long_lines[h]&g;
                    if(card(r)==1){
                        for(int t=0;t<nb;t++)if(block[t]&r){g^=block[t];break;}
                    }
                }
            }while(old!=g);
            for(int t=0;t<nb;t++)if(!(g&block[t]))forced[t]|=block[j];
        }
        for(int t=0;t<nb;t++){
            Mask s=forced[t];
            if(card(s)<4)continue;
            if(cube(s))return false;
            large[nd++]=s;
        }
        return true;
    }
    // Each two-position component has a constant marginal. Grow a component
    // from one edge by crossing its degree-two vertices.
    bool pair_rules(int a,int b){
        Mask row[7],col[7],left[7];
        for(int i=0;i<w[a];i++)left[i]=row[i]=view(b,level[a][i]);
        for(int j=0;j<w[b];j++)col[j]=view(a,level[b][j]);
        for(int i=0;i<w[a];i++)while(left[i]){
            Mask u=bit(i),v=left[i]&-left[i],old_u,old_v;
            do{
                old_u=u;old_v=v;
                for(Mask z=u;z;z&=z-1)if(card(row[first(z)])==2)v|=row[first(z)];
                for(Mask z=v;z;z&=z-1)if(card(col[first(z)])==2)u|=col[first(z)];
            }while(u!=old_u||v!=old_v);
            // Remove just the edges in this component, including the seed.
            left[i]&=left[i]-1;
            for(Mask z=u;z;z&=z-1){
                int r=first(z);
                if(card(row[r])==2)left[r]=0;
                else for(Mask t=v;t;t&=t-1)if(card(col[first(t)])==2)left[r]&=~bit(first(t));
            }
            if(!dom[a].impose(u)||!dom[b].impose(v))return false;
            if(card(u)>1&&card(v)>1)rules.push_back({a,b,u,v});
        }
        return true;
    }
    bool rectangles(int a,int b,Mask c){
        Mask r[7]={};
        for(;c;c&=c-1){
            int t=first(c);
            r[x[a][t]]|=bit(x[b][t]);
        }
        for(int i=0;i<w[a];i++)for(int j=0;j<i;j++){
            Mask h=r[i]&r[j];
            if(card(h)>=2&&(!dom[a].impose(bit(i)|bit(j))||!dom[b].impose(h)))return false;
        }
        return true;
    }
    bool domains(){
        rules.clear();
        for(int i=0;i<3;i++){
            dom[i].init(w[i]);
            for(int p=0;p<w[i];p++){
                Mask a=0;
                for(Mask v=level[i][p];v;v&=v-1){
                    int t=first(v);
                    other[i][t]=view(i,along[i][t])^bit(p);
                    a|=other[i][t];
                }
                alternatives[i][p]=a;
                if(w[i]==4){if(card(a)!=3)return false;}
                else{
                    bool twice=w[i]==5 && card(level[i][p])+32-n>12;
                    if(!dom[i].restrict_to(alph[w[i]].uncovered(p,a),twice))return false;
                }
                non_even[i][p]=card(view((i+1)%3,level[i][p]))>=4||card(view((i+2)%3,level[i][p]))>=4?48:43;
            }
        }
        for(int i=0;i<3;i++)for(int j=0;j<i;j++){
            if(!pair_rules(i,j))return false;
            for(int l=0;l<nd;l++)if(!rectangles(i,j,large[l]))return false;
        }
        for(auto& d:dom)d.finish();
        return true;
    }
    // In a bipartite forest each new row meets a column component at most once.
    bool forest(int a,int b,int s,Mask c) const {
        Mask row[7]={},part[7]={};
        for(;c;c&=c-1){
            int t=first(c);
            row[first(tab[a]->part[s][x[a][t]])]|=bit(first(tab[b]->part[s][x[b][t]]));
        }
        for(int i=0;i<w[a];i++)if(card(row[i])>=2){
            Mask group=row[i];
            for(Mask u=row[i];u;u&=u-1){
                Mask prev=part[first(u)];
                if(card(prev&row[i])>=2)return false;
                group|=prev;
            }
            for(Mask u=group;u;u&=u-1)part[first(u)]=group;
        }
        return true;
    }
    bool ranks() const {
        for(auto r:rules)if(!(tab[r.x]->sides(r.a)&tab[r.y]->sides(r.b)))return false;
        for(int h=0;h<nd;h++){
            Mask g=large[h];
            if(tab[0]->sides(view(0,g))&tab[1]->sides(view(1,g))&tab[2]->sides(view(2,g)))continue;
            for(int a=0;a<3;a++)for(int b=0;b<a;b++)for(int s=0;s<2;s++)
                if(!forest(a,b,s,g))return false;
        }
        return true;
    }
    bool escapes(int i,int p,int s,Mask choices) const {
        return choices&&((tab[i]->part[s][p]&choices)||!tab[i]->constant(s,choices));
    }
    // Necessary context and move tests for a nonempty even subset at i=p.
    bool possible_even(int i,int p) const {
        int j=(i+1)%3,k=(i+2)%3;
        Mask g=level[i][p],old;
        do{
            old=g;
            for(int s=0;s<2;s++){
                Mask need=low(w[i])&~tab[i]->part[s][p];
                Mask rest=g;
                while(rest){
                    int v=first(rest); Mask context=0,alt=0;
                    for(Mask u=rest;u;u&=u-1){
                        int e=first(u);
                        if((tab[j]->part[s][x[j][v]]&bit(x[j][e]))&&(tab[k]->part[s][x[k][v]]&bit(x[k][e]))){
                            context|=bit(e);alt|=other[i][e];
                        }
                    }
                    rest^=context;
                    if(!escapes(i,p,1-s,alt)){g^=context;continue;}
                    for(Mask u=need;u;){
                        auto f=tab[i]->part[s][first(u)];
                        u&=~f;
                        if(escapes(i,p,1-s,alt&~f))need&=~f;
                    }
                }
                if(need||!g)return false;
            }
            for(Mask u=g;u;u&=u-1){
                int v=first(u);
                if(card(g&level[j][x[j][v]])<2||card(g&level[k][x[k][v]])<2)g&=~bit(v);
            }
        }while(old!=g);
        return g!=0;
    }
    bool prices() const {
        for(int i=0;i<3;i++){
            int room=128-4*n;
            for(int p=0;p<w[i];p++){
                int price=4*card(level[i][p]);
                if(price>=48)continue;
                int minimum=0;
                if(tab[i]->covered(p,alternatives[i][p]))minimum=48;
                else if(!possible_even(i,p))minimum=non_even[i][p];
                room-=max(0,minimum-price);
                if(room<=0)return false;
            }
        }
        return true;
    }
    void process(){
        assert(n>=20&&n<32);
        if(!components()||!implications())return;
        ++blocked;
        if(!domains())return;
        ++filtered;
        bool sent=false;
        for(auto a:dom[0].options)for(auto b:dom[1].options)for(auto c:dom[2].options){
            tab[0]=a;tab[1]=b;tab[2]=c;
            if(!ranks())continue;
            ++assigned;
            if(!prices())continue;
            if(!sent){
                sent=true;
                ++projections;
                cout<<'T';
                for(int r=0;r<n;r++)cout<<' '<<x[0][r]<<x[1][r]<<x[2][r];
                cout<<'\n';
            }
            ++solutions;
            cout<<'A';
            for(int i=0;i<3;i++)for(int s=0;s<2;s++){
                cout<<' ';
                for(int p=0;p<w[i];p++)cout<<first(tab[i]->part[s][p]);
            }
            cout<<'\n';
        }
    }
} triple;

