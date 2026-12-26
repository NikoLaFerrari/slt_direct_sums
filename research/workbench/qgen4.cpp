#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <vector>
#include <iostream>
#include <map>
#include <set>
#include <cassert>
using namespace std;
using m=unsigned;
const int N=1<<16;
m flip4[4][N], active[4],axis[4];
int pc[N],ec[N];
bool seen[N],rank2[N];
int full=65535;
m dirs[4][2];
struct Check{
    int dim;
    using wide=unsigned long long;
    wide sig[4][3];
    int id[4][3][16];
    int s3[4];
    int n;
    Check(int d){
        dim=d;
        n=1<<dim;
        for(int i=0;i<dim;i++){
            s3[i]=n+i*n/2;
            for(int j=0;j<3;j++)sig[i][j]=0;
            for(int x=0;x<n;x++){
                int y=(x&((1<<i)-1))|((x>>(i+1))<<i);
                id[i][0][x]=x&~(1<<i);
                id[i][1][x]=x|(1<<i);
                id[i][2][x]=s3[i]+y;
            }
        }
    }
    bool check(int V,int F,const m *absent){
        wide s=V;
        for(int i=0;i<dim;i++){
            m A=(F>>i&1)?(1<<n)-1:absent[i];
            while(A){
                int j=countr_zero(A);A&=A-1;
                s|=1ull<<id[i][2][j];
            }
        }
        // any nonempty pseudocube must include a sign assignment, and
        // a star present requires both neighbors on every other coordinate.
        int pi[4][52][2];
        for(int w=0;w<n;w++)for(int i=0;i<dim;i++){
            pi[i][w][0]=w^(1<<i);pi[i][w][1]=id[i][2][w];
            int t=id[i][2][w];
            pi[i][t][0]=id[i][0][w];pi[i][t][1]=id[i][1][w];
            for(int k=0;k<dim;k++)if(k!=i)pi[k][t][0]=pi[k][t][1]=id[i][2][w^(1<<k)];
        }
        while(s){
            wide old=s;
            for(int i=0;i<dim;i++){
                for(wide z=s;z;z&=z-1){
                    int j=countr_zero(z);
                    if(!(s&(1ull<<pi[i][j][0]|1ull<<pi[i][j][1])))s^=1ull<<j;
                }
            }
            if(s==old)return false;
        }
        return true;
    }
};
Check four(4),three(3);
m proj3[4][N];
bool ok3(int L,m *miss){
    for(int i=0;i<4;i++){
        int k=0;
        m absent[3];
        for(int j=0;j<4;j++) if(i!=j)absent[k++]=proj3[i][miss[j]&L];
        if(!three.check(proj3[i][L],0,absent))return false;
    }
    return true;
}
using key=array<short,14>;
int bestAll[65536],mono[65536],okayL[65536];
int evalMax(int W,m *miss) {
    if(!W)return 0;
    if(bestAll[W])return bestAll[W]-1;
    int a=W&-W,y=W^a,val=0;
    for(int z=y;;z=(z-1)&y) {
        int C=z|a;
        if(!okayL[C])okayL[C]=rank2[C]&&ok3(C,miss)?1:-1;
        if(okayL[C]>0)val=max(val,ec[C]+evalMax(y^z,miss));
        if(val==ec[W]||!z)break;
    }
    bestAll[W]=val+1;
    return val;
}
set<key> out;
void solve(int V){
    m miss[4];int shadow=0;
    for(int j=0;j<4;j++){
        miss[j]=V&~flip4[j][V];
        if((V|flip4[j][V])==65535)shadow|=1<<j;
    }
    int fac[16];
    fill(fac,fac+16,-1);
    for(int A=0;A<16;A++)if(four.check(V,A,miss)){
        for(int B=A&shadow;;B=(B-1)&A&shadow){
            fac[B]=max(fac[B],pc[A]);
            if(!B)break;
        }
    }
    if(fac[0]<0)return;
    fill(bestAll,bestAll+65536,0);fill(okayL,okayL+65536,0); int qrank[65536]={};int trials=0;
    for(int Z=0;Z<16;Z++){
        if(!V)continue;
        int all=V;
        for(int i=0;i<4;i++)if(!(Z>>i&1))all&=flip4[i][V];
        for(int Q=all;;Q=(Q-1)&all){
            int todo=Q,L=0;int edge[4]={};
            bool ok=true;int comps[16],nc=0,closures[16],extra=0;
            while(todo){
                int C=todo&-todo,H=C;
                while(1){
                    for(int i=0;i<4;i++)if(!(Z>>i&1))H|=flip4[i][C];
                    if((H&Q)==C)break;
                    C=(H&Q);
                }
                todo^=C;
                for(int l=0;l<nc;l++)for(int i=0;i<4;i++){
                    int D=flip4[i][comps[l]]&C;
                    if(pc[D]<4)continue;
                    for(int j=0;j<4;j++)if(j!=i){
                        int B=D|flip4[j][D];
                        if(((int)flip4[i][B]|B)==65535)ok=false;
                    }
                }
                if(!ok)break;
                closures[nc]=H;comps[nc++]=C;
                if(!qrank[H])qrank[H]=rank2[H]&&ok3(H,miss)?1:-1;
                if(qrank[H]<0){ok=false;break;}
                L|=H;
                for(int i=0;i<4;i++)edge[i]|=(H&flip4[i][H]);
            }
            if(ok){
                int group[16];int count=0;
                for(int l=0;l<nc;l++){
                    int tmp=closures[l];
                    for(int i=0;i<count;)if(group[i]&tmp)tmp|=group[i],group[i]=group[--count];else i++;
                    group[count++]=tmp;
                }
                for(int l=0;l<count;l++){
                    int v=group[l];
                    if(!qrank[v])qrank[v]=rank2[v]&&ok3(v,miss)?1:-1;
                    if(qrank[v]<0){extra=1;break;}
                    for(int k=0;k<l;k++)for(int i=0;i<4;i++){
                        int D=flip4[i][group[k]]&v;
                        if(pc[D]<4)continue;
                        for(int j=0;j<4;j++)if(j!=i)for(int w=0;w<2;w++){
                            int mask=0;
                            for(int x=0;x<16;x++)if((x>>i&1)==w)mask|=1<<x;
                            int B=(D|flip4[j][D])&mask;
                            if(pc[B]==8)extra=1;
                        }
                    }
                }
                int maxE=evalMax(L,miss);
                int loss=ec[L]-maxE;
                int U=4*pc[V]-2*ec[V],UU=0,J=0;
                for(int i=0;i<4;i++){UU+=pc[L&miss[i]];J+=pc[edge[i]]/2;}
                for(int B=0;B<16;B++)if(fac[B]>=0){
                    int Up=U;
                    for(int i=0;i<4;i++)if(B>>i&1)Up+=8-pc[miss[i]];
                    Up=max(Up,U+loss);int v=12-8*pc[V]+3*ec[V]+8*pc[Q]+12*pc[B]-12*pc[Z]-Up-UU;
                    if(v>trials){
                        trials=v;
                        cerr<<V<<' '<<Q<<' '<<Z<<' '<<B<<' '<<v<<" bad\n";
                    }
                    if(!Q&&!Z)out.insert({(short)pc[V],(short)ec[V],0,0,(short)Up,0,(short)fac[B],(short)pc[B],0,0,0,0,0});
                    out.insert({(short)pc[V],(short)ec[V],(short)pc[L],(short)J,(short)Up,(short)UU,(short)fac[B],(short)pc[B],1,(short)pc[Z],(short)pc[Q],(short)extra,(short)loss,(short)maxE});
                }
            }
            if(!Q)break;
        }
    }
}
int main(){
    for(m a=0;a<N;a++){
        pc[a]=popcount(a);rank2[a]=true;
        for(int i=0;i<4;i++){
            int b=1<<i;
            for(m s=a;s;s&=s-1){
                int j=countr_zero(s);
                flip4[i][a]|=1<<(j^b);
                proj3[i][a]|=1<<((j&(b-1))|((j>>(i+1))<<i));
            }
            if((a|flip4[i][a])==65535)rank2[a]=false;
            ec[a]+=popcount(a&flip4[i][a])/2;
        }
    }
    int orbs=0;
    for(int a=1;a<N;a++)if(!seen[a]){
        orbs++;
        array<int,4> p{0,1,2,3};
        do{
            for(int v=0;v<16;v++){
                int rot=0;
                for(m s=a;s;s&=s-1){
                    int j=countr_zero(s),y=v;
                    for(int i=0;i<4;i++)if(j>>i&1)y^=1<<p[i];
                    rot|=1<<y;
                }
                seen[rot]=true;
            }
        }while(next_permutation(p.begin(),p.end()));
        solve(a);
    }
    cerr<<orbs<<" masks reps, "<<out.size()<<" cols\n";
    for(auto &k:out){for(int v:k)cout<<v<<" ";cout<<'\n';}
}
