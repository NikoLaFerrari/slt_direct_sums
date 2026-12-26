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
using key=array<short,13>;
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
    for(int L=V;;L=(L-1)&V){
        if(rank2[L]&&ok3(L,miss)){
            m mix[4];int U=0,UU=0;
            int Q[5]={};
            for(int j=0;j<4;j++){
                mix[j]=pc[L&flip4[j][V&~L]];
                U+=mix[j]+pc[miss[j]];
                UU+=pc[miss[j]&L];
            }
            for(int Z=0;Z<16;Z++){
                int h=L;
                for(int j=0;j<4;j++)if(!(Z>>j&1))h&=flip4[j][L];
                Q[pc[Z]]=max(Q[pc[Z]],pc[h]);
            }
            for(int B=0;B<16;B++)if(fac[B]>=0){
                int Up=U;
                for(int j=0;j<4;j++)if(B>>j&1)Up+=8-pc[miss[j]]-mix[j];
                if(!L)out.insert({(short)pc[V],(short)ec[V],0,0,(short)Up,0,(short)fac[B],(short)pc[B],0,0,0,0,0});
                for(int z=0;z<=4;z++){
                    if(z&&Q[z]==Q[z-1])continue;
                    out.insert({(short)pc[V],(short)ec[V],(short)pc[L],(short)ec[L],(short)Up,(short)UU,(short)fac[B],(short)pc[B],1,(short)z,(short)Q[z],(short)(4*pc[L]-2*ec[L]),0});
                }
            }
        }
        if(!L)break;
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
