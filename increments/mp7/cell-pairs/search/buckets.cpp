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
 for(int x:t.A)for(int y:t.B)free[x^y]=true;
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
  if(out.groups>0)return;
  if(depth==5){
    out.nReps++;
    if(a!=255)out.lost++;
    else if(b!=255)out.privatebit++;
    int edges=0;
    for(int i=0;i<5;i++)for(int j=0;j<i;j++)if(C[i]&C[j])edges++;
    if(a==255&&b==255&&edges<8)out.duplicate++;
    if(edges<=7){copy(C,C+5,out.edge);best=edges;out.groups=1;}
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
struct Plan{int X,Y;Result r;};
V select(const V&s,int D,int x,int y){
 V t;
 for(int v:s)if((v&D)==x||(v&D)==y)t.push_back((v&~D)|((v&D)==x?0:(D&-D)));
 return t;
}
bool group(const Orbit&t,int d,vector<Plan>&w,int&succeed,int&freq){
 int low=d&-d;
 auto sub=[&](int x,int y){
   V A=select(t.A,d,x,y),B=select(t.B,d,x,y);
   if(A.empty()||B.empty()){w.push_back({x,y,{}});return true;}
   for(int a:A)for(int b:B)if(__builtin_popcount(a^b)<3){freq++;return false;}
   auto r=solve(Orbit("",0,0,A,B,t.gates));
   if(r.groups>7)return false;
   w.push_back({x,y,r});return true;
 };
 bool ok=true;
 for(int x=d;;x=(x-1)&d){
  for(int y=(x-1)&d;y<x; y=(y-1)&d){
    if(!sub(x,y))ok=false;else succeed++;
    if(y==0)break;
  }
  if(x==0)break;
 }
 return ok;
}
int main(int argc,char**argv){
 int maxSize=argc<2?2:atoi(argv[1]);
 cout<<unitbuf;
 for(string n:{"path","matching"}){
   ifstream f(n+".txt");set<int> keep;int id,a;S s;string A,B,line;
   { ifstream h(n+"-transverse.txt");while(getline(h,line)){stringstream ss(line);ss>>id>>a;if(a==8)keep.insert(id);} }
   { set<tuple<int,int,int>> seen;for(string k:{"-shift.txt","-partial.txt"}){
      ifstream h(n+k);while(getline(h,line)){int i,j;stringstream ss(line);ss>>id>>i>>j;seen.insert({id,i,j});if(seen.count({id,j,i}))keep.erase(id);} } }
   int total=0,success=0;map<int,int>count,best2,loss;
   ofstream out(n+"-buckets.txt");
   while(f>>id>>a>>A>>B>>s[0]>>s[1]>>s[2]>>s[3]>>s[4]){
     if(!keep.count(id))continue;total++;
     Orbit t("",0,0,parse(A),parse(B),s);
     bool found=false;int peak=0,minFail=6;
     for(int len=2;len<=maxSize&&!found;len++)for(int d=3;d<256&&!found;d++)if(__builtin_popcount(d)==len){
        int ok=0,skip=0;vector<Plan>w;
        if(group(t,d,w,ok,skip)){found=true;count[len]++;success++;
          for(auto&r:w){out<<id<<" "<<d<<" "<<r.X<<" "<<r.Y<<" "<<r.r.groups;for(int k:r.r.edge)out<<" "<<k;out<<"\n";}
        }
        if(len==2){peak=max(peak,ok);minFail=min(minFail,skip);}
     }
     best2[peak]++;loss[minFail]++;
   }
   cout<<n<<" total "<<total<<" success "<<success<<": ";
   for(auto [k,v]:count)cout<<k<<"="<<v<<" ";cout<<" best2 ";for(auto [k,v]:best2)cout<<k<<"="<<v<<" ";cout<<" lost ";for(auto [k,v]:loss)cout<<k<<"="<<v<<" ";cout<<endl;
 }
}
