#include <iostream>
#include <string>
#include <vector>
#include "cadical.hpp"
using namespace std;
int main() {
    ios::sync_with_stdio(false);cin.tie(nullptr);
    CaDiCaL::Solver solver; solver.set("phase",0); solver.set("forcephase",1); solver.set("walk",0); solver.set("lucky",0); solver.set("target",0);
    int x;
    while(cin>>x) {
      if(x==2147483647) {
        int n,lim,a;cin>>n>>lim>>a;
        solver.limit("conflicts",lim);
        for(int i=0;i<a;++i){int v;cin>>v;solver.assume(v);}
        int ret=solver.solve();
        cout<<ret;
        if(ret==10) for(int i=1;i<=n;++i) if(solver.val(i)>0) cout<<' '<<i;
        cout<<endl;
      } else if (x==2147483646) {
        int n;cin>>n;solver.phase(n);
      } else if(x==2147483645){
        int n;cin>>n;solver.freeze(n);
      } else solver.add(x);
    }
}
