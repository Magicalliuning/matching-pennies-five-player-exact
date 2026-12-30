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
V shift(V s,int u,int v){
 int x=1<<u,y=1<<v;
 bool hit[256]={};for(int i:s)hit[i]=true;
 for(int &i:s)if((i&x)==0&&(i&y)&&!hit[i^x^y])i^=x^y;
 return s;
}
struct Answer{int mode;Result res;};
Answer one(const Orbit&t,int u,int v){
 for(int f:{1,2,3}){
   V A=(f&1)?shift(t.A,u,v):t.A;
   V B=(f&2)?shift(t.B,u,v):t.B;
   auto ans=solve(Orbit("t",0,31,A,B,t.gates));
   if(ans.groups<=7)return {f,ans};
 }
 return {};
}
int main(){
 for(string n:{"path","matching"}){
  ifstream f(n+".txt");int i,a;S s;string A,B;map<int,int> h;int solved=0,check=0,any=0;
  ofstream out(n+"-shift.txt");
  while(f>>i>>a>>A>>B>>s[0]>>s[1]>>s[2]>>s[3]>>s[4]){
   if(a!=31)continue;
   Orbit t(n.substr(0,1),i,a,parse(A),parse(B),s);
   if(solve(t).groups<=7) continue;
   check++;
   bool flag=false;
   bool ok[8][8]={};int hits=0;
   for(int u=0;u<8;u++)for(int v=0;v<8;v++)if(u!=v){
      auto ans=one(t,u,v);
      if(!ans.mode)continue;
      ok[u][v]=1;
      hits++;
      out<<i<<" "<<u<<" "<<v<<" "<<ans.mode<<" "<<ans.res.groups;
      for(int z:ans.res.edge)out<<" "<<z;
      out<<"\n";
      flag|=ok[v][u];
   }
   bool circ=flag;
   for(int k=0;k<8;k++)for(int u=0;u<8;u++)for(int v=0;v<8;v++)ok[u][v]|=(ok[u][k]&&ok[k][v]);
   for(int k=0;k<8;k++)circ|=ok[k][k];
   if(hits)any++;
   solved+=flag;h[circ]++;
  }
  cout<<n<<" tested="<<check<<" one orientation="<<any<<" both="<<solved<<" cycle="<<h[1]<<" remain="<<h[0]<<"\n";
 }
}
