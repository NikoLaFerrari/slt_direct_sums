from pathlib import Path
f=Path('costwide.cpp').read_text();i=f.index(' set<int> forced;');j=f.index('    int idx=k++;',i)
mid=''' for(int k=0;k<int(item.size());k++)for(M z=item[k].u;z;z&=z-1)by[countr_zero(z)].push_back(k);
 vector<vector<int>> mandatory;
 for(M m=plane;m;m&=m-1){
    int i=countr_zero(m),n=0;
    for(int j=0;j<5;j++)n+=(plane>>(i^(1<<j)))&1;
    if(n>3)continue;
    for(M g=1;g<32;g++)if(popcount(g)==n){
        vector<int> opts;
        for(int k:by[i]){
            M z=0;for(M s=item[k].u;s;s&=s-1)z|=1u<<(countr_zero(s)&g);
            if(popcount(z)!=1<<n)opts.push_back(k);
        }
        assert(!opts.empty());mandatory.push_back(move(opts));
    }
 }
 auto cmp=[](const auto &a,const auto&b){return a.size()!=b.size()?a.size()<b.size():a<b;};
 sort(mandatory.begin(),mandatory.end(),cmp);
 if(mandatory.empty()){cout<<"NO FORCE "<<plane<<endl;return 0;}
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
 auto ps=parts(exc.size());
 for(auto &p:ps)for(auto &q:ps){
    if(q<p)continue;
    set<pair<int,int>> pairs;
    for(int i=0;i<int(exc.size());i++)pairs.insert({p[i],q[i]});
    if(pairs.size()!=exc.size())continue;
'''
src=f[:i]+mid+f[j:]
src=src.replace('if(max(lowr,lowc)>cost)return false;', '''if(max(lowr,lowc)>cost)return false;
    for(int p=0;p<n;p++)if(row[es[p].r].cost+col[es[p].c].cost>cost)return false;''')
src=src.replace('if(b.cost+lowc-col[c].cost+st+o.w>budget)continue;', '''if(b.cost+lowc-col[c].cost+st+o.w>budget)continue;
            if(a.cost+b.cost+st+o.w>budget)continue;''')
Path('costanchors.cpp').write_text(src)
