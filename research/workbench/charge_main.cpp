// Verify the finite arithmetic for the restricted three-by-three grid.
// At most one label may attain the exceptional bound at t=4.
int minimum(int q,int left,bool used){
 if(!q)return 0;
 int best=INT_MAX;
 constexpr int b[]={10,8,6,2,-2,-4,-5,-10,-10,-10,-10};
 for(int t=0;t<=left;t++){
   int disc=(t==4&&!used);
   best=min(best,b[t]-disc+minimum(q-1,left-t,used||disc));
 }
 return best;
}

int main(int argc,char **argv){
 if(argc<2||argc>4){
    cerr<<"Usage: charge path/to/five_bit_prices.txt [threads [single-mask]]\n";return 2;
 }
 int jobs=argc>=3?stoi(argv[2]):1;
 assert(jobs>=1);
 M single=argc==4?stoul(argv[3]):0;
 assert(argc<4||single);
 // A single case is available for diagnostics. A full run checks the
 // entire enumeration and requires a one-to-one match to the file.
 array<set<M>,7> sets;
 if(!single){
    sets=cube.enumerate<6>();
    constexpr size_t counts[]={2,22,130,623,1218,2823,4244};
    for(int t=0;t<=6;t++)assert(sets[t].size()==counts[t]);
    cerr<<"Verified the 9,062 orbits.\n";
 }
 ifstream f(argv[1]);assert(f.good());
 string line;
 vector<Case> work;
 while(getline(f,line)){
    istringstream input(line);
    Case a{};
    input>>a.t>>a.u;
    assert(input&&a.t>=0&&a.t<=6&&a.u);
    if(single&&a.u!=single)continue;
    if(!single)assert(sets[a.t].erase(a.u)==1);
    for(M m=a.u;m;m&=m-1){
       int &p=a.weights[countr_zero(m)];
       input>>p;
       assert(input&&p>=0&&p<=10*scale);
    }
    string extra;assert(!(input>>extra));
    work.push_back(a);
 }
 for(const auto &s:sets)assert(s.empty());
 assert(work.size()==(single?1:9062));
 // Put a few slow cases first to reduce idle time in parallel runs.
 const set<M> slow{996159,1013631,28049291,28036591,56077311,54482815,28049323,28049195,20949951};
 stable_partition(work.begin(),work.end(),[&](const Case&a){return slow.contains(a.u);});
 vector<Result> results(work.size());
 atomic<size_t> next{0},done{0};
 mutex output;
 auto run=[&](){
   for(;;){
     size_t i=next++;
     if(i>=work.size())return;
     results[i]=verify(work[i]);
     size_t n=++done;
     if(n%1000==0||slow.contains(work[i].u)){
       lock_guard<mutex> lock(output);
       cerr<<n<<"/"<<work.size()<<" completed, including "<<work[i].u<<endl;
     }
   }
 };
 vector<thread> pool;
 for(int k=0;k<jobs;k++)pool.emplace_back(run);
 for(auto &th:pool)th.join();
 assert(done==work.size());
 if(single){cout<<"Single mask only: "<<single<<" verified.\n";return 0;}
 array<Result,7> total{};
 for(size_t i=0;i<work.size();i++){
    auto &sum=total[work[i].t];auto r=results[i];
    sum.layers+=r.layers;sum.all.add(r.all);sum.small.add(r.small);
 }
 cout<<"t layers general price_only grids nodes trials ternary price_only grids nodes trials\n";
 for(int i=0;i<=6;i++){
   cout<<i<<" "<<total[i].layers;
   for(auto s:{total[i].all,total[i].small})
      cout<<" "<<s.tests<<" "<<s.priced<<" "<<s.runs<<" "<<s.nodes<<" "<<s.tries;
   cout<<"\n";
 }
 assert(minimum(3,10,false)>0&&minimum(4,10,false)>8);
 cout<<"Restricted lower bounds for q=3,4 are "<<minimum(3,10,false)<<" "<<minimum(4,10,false)<<".\n";
 cout<<"All 9,062 orbits verified.\n";
}
