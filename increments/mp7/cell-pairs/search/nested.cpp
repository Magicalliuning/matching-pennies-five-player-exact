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

int cost(const Result&r){
 int used=0;
 if(r.groups>7)return 9;
 for(int i=0;i<5;i++)for(int j=0;j<i;j++)if(r.edge[i]&r.edge[j])used|=(1<<i)|(1<<j);
 return r.groups+(6-__builtin_popcount(used))/2;
}
bool shift_pair(const Orbit&t,int&i0,int&j0,Answer&a,Answer&b){
 for(int i=0;i<8;i++)for(int j=0;j<i;j++){
   a=one(t,i,j);
   if(!a.mode||cost(a.res)>7)continue;
   b=one(t,j,i);
   if(b.mode&&cost(b.res)<=7){i0=i;j0=j;return true;}
 }
 return false;
}
void report(ostream&out,const Result&r){
 out<<" "<<cost(r);for(int k:r.edge)out<<" "<<k;
}
int recurse(ostream&out,const Orbit&t,int avail,int level,int path){
 if(t.A.empty()||t.B.empty()){out<<" vacant";return 1;}
 for(int x:t.A)for(int y:t.B)if(__builtin_popcount(x^y)<3)return -1;
 auto r=solve(t);
 if(cost(r)<=7){out<<" direct";report(out,r);return 1;}
 if(path>0){
   int i=0,j=0;Answer a,b;
   if(shift_pair(t,i,j,a,b)){
    out<<" shift "<<i<<" "<<j<<" "<<a.mode; report(out,a.res);out<<" "<<b.mode;report(out,b.res);
    return 2;
   }
 }
 if(level<=0)return -1;
 int best=INT_MAX;string found;
 for(int i=0;i<8;i++)for(int j=0;j<i;j++)if((avail>>i&1)&&(avail>>j&1)){
  int d=(1<<i)|(1<<j);
  stringstream temp;temp<<" merge "<<j<<" "<<i;
  int total=0;
  for(int x:{d,1<<i,1<<j})for(int y=(x-1)&d;y<x;y=(y-1)&d){
   auto A=select(t.A,d,x,y),B=select(t.B,d,x,y);
   int k=recurse(temp,Orbit("",0,0,A,B,t.gates),avail^(1<<i),level-1,path+1);
   if(k<0){total=-10000000;break;}
   total+=k;if(y==0)break;
  }
  if(total>0&&total<best){best=total;found=temp.str();}
  if(total==6){out<<found;return best;}
 }
 if(best<INT_MAX){out<<found;return best;}
 return -1;
}
int main(int argc,char**argv){
 int depth=argc>1?atoi(argv[1]):1;
 string n="matching";ifstream f(n+".txt");
 set<int>hard={39,82,158,177,229,267,382,386,389,421,460,462};
 int i,a;S s;string A,B;
 ofstream out("nested"+to_string(depth)+".txt");
 while(f>>i>>a>>A>>B>>s[0]>>s[1]>>s[2]>>s[3]>>s[4]){
  if(!hard.count(i))continue;
  auto t=Orbit("",0,0,parse(A),parse(B),s);
  out<<i;int r=recurse(out,t,255,depth,0);out<<endl;
  cout<<i<<" depth "<<depth<<" leaves "<<r<<endl;
 }
}
