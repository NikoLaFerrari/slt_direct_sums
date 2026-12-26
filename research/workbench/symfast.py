from pathlib import Path
src=Path('costsmall.cpp').read_text()
src=src.replace('vector<int> exc;', 'vector<int> exc;vector<int> least;int floor_rank=0;')
src=src.replace('if(o.w>rem)break;', 'if(o.w>rem)break;if(least[k]<floor_rank)continue;')
src=src.replace('vector<vector<int>> starts;', '''int lim=int(item.size());
 least.assign(lim,lim);
 unordered_map<M,int> ids;
 for(int k:mandatory.front())ids[item[k].u]=k;
 array<int,5> per={0,1,2,3,4};
 do{
   for(int a=0;a<32;a++){
     int table[32];
     for(int i=0;i<32;i++){int w=a;for(int j=0;j<5;j++)if(i>>j&1)w^=1<<per[j];table[i]=w;}
     auto image=[&](M x){M res=0;for(;x;x&=x-1)res|=1u<<table[countr_zero(x)];return res;};
     if(image(plane)!=plane)continue;
     for(int k=0;k<lim;k++)if(auto p=ids.find(image(item[k].u));p!=ids.end())least[k]=min(least[k],p->second);
   }
 }while(next_permutation(per.begin(),per.end()));
 vector<vector<int>> starts;''')
src=src.replace('exc=seed;', '''exc=seed;
 floor_rank=lim;
 for(int k:seed)if(ids.count(item[k].u))floor_rank=min(floor_rank,k);
 if(any_of(seed.begin(),seed.end(),[](int k){return least[k]<floor_rank;}))continue;''')
Path('costsym.cpp').write_text(src)
