from pathlib import Path
src=Path('costanchors.cpp').read_text().replace('vector<Layer> item;','#include "dual.hpp"\nvector<Layer> item;')
src=src.replace('int budget;', 'int budget;Demand need{plane,plane,plane,plane},saveD[45];')
src=src.replace('es[n++]={i,j,k};','saveD[n]=need;need=need.add(item[k]);es[n++]={i,j,k};').replace('st-=item[es[--n].k].w;', 'st-=item[es[--n].k].w;need=saveD[n];')
src=src.replace('if(max(lowr,lowc)>cost)', 'if(need.bound()>scale*cost||max(lowr,lowc)>cost)')
src=src.replace('tries++;','tries++;if(need.add(o).bound()>(budget-st-o.w)*scale)continue;')
src=src.replace('if(banned(r,c)&item[k].q)return false;', 'if(banned(r,c)&item[k].q)return false; if(need.add(item[k]).bound()>(budget-st-item[k].w)*scale)return false;')
src=src.replace('item=data;', '''prices.build(plane,data);
 cerr<<"lp "<<4.0*prices.sum(plane)/scale<<" layers "<<data.size()<<endl;
 if(4*prices.sum(plane)>w*scale){cout<<"NONE "<<plane<<" "<<w<<" 0 0 0"<<endl;return 0;}
 for(auto l:data)if(l.w<=w&&Demand{plane,plane,plane,plane}.add(l).bound()<=(w-l.w)*scale)item.push_back(l);
 ''')
src=src.replace('assert(!opts.empty());mandatory.push_back(move(opts));','if(opts.empty()){cout<<"NONE "<<plane<<" "<<w<<" 0 0 0"<<endl;return 0;}mandatory.push_back(move(opts));')
src=src.replace('if(n>3)continue;', 'if(n>3){if(by[i].empty()){cout<<"NONE "<<plane<<" "<<w<<" 0 0 0"<<endl;return 0;}mandatory.push_back(by[i]);continue;}')
src=src.replace('if(!fixed){\n        cout', '''if(!fixed&&need.u1){
        M z=need.u1;int best=countr_zero(z);
        for(;z;z&=z-1)if(by[countr_zero(z)].size()<by[best].size())best=countr_zero(z);
        for(int i=0;i<=nr;i++)opts(cmd,i,best,true);
        if(cmd.empty())return false;
        fixed=true;
    }
    if(!fixed){
        cout''')
Path('costfast.cpp').write_text(src)
