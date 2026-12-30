#include <bits/stdc++.h>
using namespace std;
using V=vector<int>;
using M=array<int,8>;
using S=array<int,5>;
using Mat=array<array<int,8>,8>;
struct Orbit {
 string label;
 V A,B;
 S gates;
 int flags;
 int hu[2][8][2]{};
 int hc[2][8][8][4]{};
 unsigned char ac[256]{},bc[256]{};
 Orbit(string s,int id,int f,V v,V w,S g): label(s+to_string(id)),A(v),B(w),gates(g),flags(f){
  for(int c=0;c<2;c++)for(int x:(c?B:A)){
   (c?bc:ac)[x]=1;
   for(int i=0;i<8;i++){
    hu[c][i][x>>i&1]++;
    for(int j=0;j<8;j++)hc[c][i][j][(x>>i&1)+2*(x>>j&1)]++;
   }
  }
 }
};
V parse(string h){V v;for(int i=0;i<256;i++)if(stoi(h.substr((255-i)/4,1),nullptr,16)>>(i%4)&1)v.push_back(i);return v;}
struct Result {int groups=0,lost=0,privatebit=0,duplicate=0,nReps=0,nMin=0;int edge[5]={};};
Result solve(const Orbit&t) {
 Result out;
 bool free[256]={};
 for(int x:t.A)for(int y:t.B)free[x&~y]=true;
 vector<int> cuts;
 for(int x=1;x<256;x++){
  bool ok=true;
  for(int y=0;y<256;y++)if(free[y]&&!(x&y)){ok=false;break;}
  if(!ok)continue;
  for(int z:cuts)if((x&z)==z){ok=false;break;}
  if(ok)cuts.push_back(x);
 }
 out.nMin=cuts.size();
 sort(cuts.begin(),cuts.end(),[](int x,int y){return __builtin_popcount(x)<__builtin_popcount(y);});
 int C[5];int best=9;
 auto rec=[&](auto&&self,int depth,int a,int b,int start,int size)->void{
  if(depth==5){
    out.nReps++;
    if(a!=255)out.lost++;
    else if(b!=255)out.privatebit++;
    int edges=0;
    for(int i=0;i<5;i++)for(int j=0;j<i;j++)if(C[i]&C[j])edges++;
    if(a==255&&b==255&&edges<8)out.duplicate++;
    if(edges<best){copy(C,C+5,out.edge);best=edges;}
    return;
  }
  for(int j=start;j<(int)cuts.size();j++){
    int x=cuts[j];
    if(size+__builtin_popcount(x)*(5-depth)>16)break;
    if(x&b)continue;
    C[depth]=x;
    self(self,depth+1,a|x,b|(a&x),j,size+__builtin_popcount(x));
  }
 };
 rec(rec,0,0,0,0,0);out.groups=best;
 return out;
}
int main(){
 for(string name:{"path","matching"}){
   ifstream in(name+".txt");int i,f;string A,B;S g;int total=0;map<int,int> bySize,byFull,byN;int agree=0;
   ofstream log(name+"-transverse.txt");
   while(in>>i>>f>>A>>B>>g[0]>>g[1]>>g[2]>>g[3]>>g[4]){
     Orbit x(name.substr(0,1),i,f,parse(A),parse(B),g);
     auto h=solve(x);byFull[h.groups]++;if(h.groups>8){cout<<"logic error "<<i<<"\n";return 1;}
     if(f!=31)continue;
     total++;bySize[h.groups]++;byN[h.nReps]++;
     if(h.groups==8)agree+=h.nReps>1;
     log<<i<<" "<<h.groups<<" "<<h.nMin<<" "<<h.nReps<<" "<<h.lost<<" "<<h.privatebit<<" "<<h.duplicate;
     for(int a:h.edge)log<<" "<<a;log<<"\n";
   }
   cout<<name<<" full";for(auto [a,b]:byFull)cout<<" "<<a<<":"<<b;cout<<"\n";
   cout<<"filtered "<<total<<" min";for(auto [a,b]:bySize)cout<<" "<<a<<":"<<b;cout<<" flexible="<<agree<<"\n";
   cout<<"counts";for(auto [a,b]:byN)cout<<" "<<a<<":"<<b;cout<<"\n";
 }
}
