constexpr int scale=16384;
struct Prices{
 int price[32]{};
 int lookup[4][256]{};
 void settable(){
  for(int z=0;z<4;z++)for(int x=1;x<256;x++)
    lookup[z][x]=lookup[z][x&(x-1)]+price[8*z+countr_zero(unsigned(x))];
 }
 int sum(M a)const{return lookup[0][a&255]+lookup[1][a>>8&255]+lookup[2][a>>16&255]+lookup[3][a>>24];}
 int value(const Layer &l)const{return 4*sum(l.u)-3*sum(l.d)-2*sum(l.t);}
 void build(M mask,const vector<Layer>&ls){
  // Heuristic simplex to seek good prices. Feasibility is checked exactly below.
  int idx[32],n=0;
  for(M a=mask;a;a&=a-1)idx[n++]=countr_zero(a);
  using Row=array<double,32>;
  Row inv[32]={},dual{},cost{},pos{},step{};
  for(int i=0;i<n;++i){inv[i][i]=1;cost[i]=3;pos[i]=4;}
  for(int it=0;it<20*n+100;it++){
   for(int i=0;i<n;i++){
     dual[i]=0;for(int j=0;j<n;j++)dual[i]+=inv[j][i]*cost[j];
   }
   for(int i=0;i<n;i++)price[idx[i]]=int(round(scale*clamp(dual[i],-100.,100.)));
   settable();
   // An additional variable -e_i allows oversupply of demand i.
   int best=2,k=-1,extra=-1;
   for(int i=0;i<n;i++)if(-price[idx[i]]>best){best=-price[idx[i]];extra=i;}
   for(int z=0;z<int(ls.size());z++){
     int profit=value(ls[z])-scale*ls[z].w;
     if(profit>best){best=profit;k=z;}
   }
   cerr<<it<<" "<<4.*sum(mask)/scale<<" "<<best<<" "<<k<<" "<<extra<<endl;
   if(k<0&&extra<0)break;
   Row col{};
   int c=k<0?0:ls[k].w;
   if(k<0)col[extra]=-1;
   else for(int i=0;i<n;i++){
     M bit=1u<<idx[i];auto &l=ls[k];
     col[i]=!(l.u&bit)?0:(l.d&bit)?1:(l.t&bit)?2:4;
   }
   int pivot=-1;double length=1e20;
   for(int i=0;i<n;i++){
      double v=0;for(int j=0;j<n;j++)v+=inv[i][j]*col[j];step[i]=v;
      if(v>1e-8&&pos[i]/v<length-1e-8){pivot=i;length=pos[i]/v;}
   }
   if(pivot<0)break;
   auto &b=inv[pivot];
   for(int j=0;j<n;j++)b[j]/=step[pivot];
   for(int i=0;i<n;i++)if(i!=pivot){
      for(int j=0;j<n;j++)inv[i][j]-=step[i]*b[j];
      pos[i]-=step[i]*length;
   }
   pos[pivot]=length;cost[pivot]=c;
  }
  for(int i=0;i<32;i++)price[i]=clamp(price[i],0,scale*10);
  settable();
  int den=scale;
  for(auto &l:ls)den=max(den,(value(l)+l.w-1)/l.w);
  for(auto &p:price)p=int(int64_t(p)*scale/den);
  settable();
  for(auto &l:ls)if(value(l)>scale*l.w)abort();
  for(auto p:price)if(p<0)abort();
 }
} prices;
struct Demand{
 M u1,u2,u3,u4;
 int bound()const{return prices.sum(u1)+prices.sum(u2)+prices.sum(u3)+prices.sum(u4);}
 Demand add(const Layer&l)const{
    return {(u1&~l.u)|(u2&l.d)|(u3&l.t),
            (u2&~l.u)|(u3&l.d)|(u4&l.t),
            (u3&~l.u)|(u4&l.d),u4&~l.u};
 }
};
