from pathlib import Path
src=Path('costplane.cpp').read_text();i=src.index('int main(');src=src[:i]+r'''int main(int argc,char **argv){
 plane=255;
 unsigned active=atoi(argv[1]);
 int w=atoi(argv[2]);
 bool half=active==240;
 triples.push_back(7);
 for(M s=1;s<=255;s++){
    if(!(s&active))continue;
    M d=0,t=0;bool ok=true;
    for(M m=s&active;m;m&=m-1){
        int i=countr_zero(m),n=0;
        for(int j=0;j<3;j++)n+=(s>>(i^(1<<j)))&1;
        if(n<2){ok=false;break;}
        if(n==2)d|=1u<<i;
        if(n==3)t|=1u<<i;
    }
    if(!ok)continue;
    int j=0;M q=0;
    for(M g=1;g<8;g++)if(popcount(g)==2){
        M a=0;for(M m=s;m;m&=m-1)a|=1u<<(countr_zero(m)&g);
        if(popcount(a)==4)q|=1u<<j;
        ++j;
    }
    assert(q);
    int cost=half?2*popcount(q)-int(q&1):popcount(q);
    item.push_back({s,d,t,q,cost});
 }
 sort(item.begin(),item.end(),[](auto a,auto b){return tie(a.w,a.u)<tie(b.w,b.u);});
 for(int k=0;k<int(item.size());k++)for(M z=item[k].u;z;z&=z-1)by[countr_zero(z)].push_back(k);
 cerr<<"items "<<item.size()<<endl;
 int idx=0; long long nodes=0,tries=0;
 for(int k:by[7]){
    exc={k};
    Grid grid;bool good=grid.solve({0},{0},w);
    if(grid.nodes>1||good){
       cerr<<k<<" "<<item[k].u<<" "<<grid.nodes<<" "<<grid.tries<<" "<<tab.size()<<endl;
    }
    nodes+=grid.nodes;tries+=grid.tries;
    if(good)return 0;
    idx++;
 }
 cout<<"NONE "<<active<<" "<<w<<" "<<nodes<<" "<<tries<<" "<<tab.size()<<endl;
}
'''
src=src.replace('cout<<x[i][j]<<" ";','cout<<(x[i][j]?item[x[i][j]-1].u:0)<<" ";')
Path('region.cpp').write_text(src)
