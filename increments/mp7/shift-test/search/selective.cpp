#include <bits/stdc++.h>
using namespace std;
using V=vector<int>;
using U=uint64_t;
V parse(string h){V v;for(int i=0;i<256;i++)if(stoi(h.substr((255-i)/4,1),nullptr,16)>>(i%4)&1)v.push_back(i);return v;}
struct Clause {int a,b; bool operator==(const Clause&o)const{return a==o.a&&b==o.b;}};
struct Star {
 int bits;
 U ban[2]{};
 vector<Clause> pairs;
};
struct Model {
 V A,B;
 int u,v,mov=0;
 vector<pair<int,int>> color[2];
 V moves;
 struct Proof{array<int,5> stars;U choice;int cost;};
 struct Pair{unsigned d;int a,b;};
 vector<Pair> conflicts;
 vector<Star> roots;
 Model(const V&x,const V&y,int i,int j):A(x),B(y),u(i),v(j){
   for(int c:{0,1}){
     auto&pts=c?B:A;bool in[256]={};for(int z:pts)in[z]=true;
     for(int z:pts){
       int y=z^(1<<u)^(1<<v);
       if(!(z>>u&1)&&(z>>v&1)&&!in[y]){
         assert(mov<64);
         color[c].push_back({z,2*mov});
         color[c].push_back({y,2*mov+1});
         moves.push_back(z);
         mov++;
       }else color[c].push_back({z,-1});
     }
   }
   bool bad[256]={};
   for(auto [x,i]:color[0])for(auto [y,j]:color[1]){
    int d=(x^y);
    if(i<0&&j<0)bad[d]=true;
    else conflicts.push_back({(unsigned)d,i,j});
   }
   for(int i=0;i<8;i++)for(int r=0;r<256;r++)if(!(r>>i&1)&&bad[r])bad[r|1<<i]=true;
   for(int S=1;S<256;S++){
     if(bad[255^S])continue;
     Star r{};r.bits=S;
     for(auto [d,i,j]:conflicts){
       if(d&S)continue;
       if(i==-1||j==-1){int z=max(i,j);r.ban[z&1]|=1ULL<<(z/2);}
       else r.pairs.push_back({i,j});
     }
     if(r.ban[0]&r.ban[1])continue;
     bool dup=false;
     for(auto&x:roots)if((x.bits&S)==x.bits&&x.ban[0]==r.ban[0]&&x.ban[1]==r.ban[1]&&x.pairs==r.pairs){dup=true;break;}
     if(!dup)roots.push_back(move(r));
   }
   sort(roots.begin(),roots.end(),[](const Star&a,const Star&b){int x=__builtin_popcount(a.bits),y=__builtin_popcount(b.bits);return x!=y?x<y:a.bits<b.bits;});
 }
 int cur[5];
 bool sat(int k,U b0,U b1,U&res){
   while(1){
    U old=b0|b1;
    for(int i=0;i<k;i++)for(auto [a,b]:roots[cur[i]].pairs){
      U ma=1ULL<<(a/2),mb=1ULL<<(b/2);
      if(ma&((a&1)?b0:b1)) ((b&1)?b1:b0)|=mb;
      if(mb&((b&1)?b0:b1)) ((a&1)?b1:b0)|=ma;
      if(b0&b1)return false;
    }
    if(old==(b0|b1))break;
   }
   for(int i=0;i<k;i++)for(auto [a,b]:roots[cur[i]].pairs){
    U ma=1ULL<<(a/2),mb=1ULL<<(b/2);
    if((ma&((a&1)?b1:b0))||(mb&((b&1)?b1:b0)))continue;
    if((ma|mb)&(b0|b1))continue;
    return sat(k,b0,b1|ma,res)||sat(k,b0|ma,b1,res);
   }
   res=b0;return true;
 }
 long long branches=0;
 bool rec(int dep,int start,int a,int b,int size,U b0,U b1,Proof&r){
  branches++;
  if(dep==5){
   int used=0,cost=0;
   for(int i=0;i<5;i++)for(int j=0;j<i;j++)if(roots[cur[i]].bits&roots[cur[j]].bits){used|=(1<<i)|(1<<j);cost++;}
   cost+=(6-__builtin_popcount(used))/2;
   if(cost>7)return false;
   if(!sat(dep,b0,b1,r.choice))return false;
   r.cost=cost;
   for(int i=0;i<5;i++)r.stars[i]=roots[cur[i]].bits;
   return true;
  }
  for(int j=start;j<(int)roots.size();j++){
   auto&x=roots[j];int S=x.bits;
   if(size+__builtin_popcount(S)*(5-dep)>16)break;
   if(b&S)continue;
   U m0=b0|x.ban[0],m1=b1|x.ban[1];
   if(m0&m1)continue;
   cur[dep]=j;
   if(rec(dep+1,j,a|S,b|(a&S),size+__builtin_popcount(S),m0,m1,r))return true;
  }
  return false;
 }
 bool find(Proof&r){return rec(0,0,0,0,0,0,0,r);}
};
int main(){
 cout<<unitbuf;
 for(string n:{"path","matching"}){
  ifstream f(n+".txt"); set<int> keep;
  { ifstream file(n+"-transverse.txt");string row;while(getline(file,row)){stringstream ss(row);int nr,c;ss>>nr>>c;if(c==8)keep.insert(nr);} }
  ifstream old(n+"-shift.txt"); set<pair<int,int>> done;
  int id,u,v,x;string line;
  while(getline(old,line)){
    stringstream ss(line);ss>>id>>u>>v;done.insert({id,u*8+v});
  }
  ofstream o(n+"-partial.txt");
  int total=0,both=0,cyc=0,one=0,check=0;long long branches=0;
  while(getline(f,line)){
   stringstream ss(line);string A,B;ss>>id>>x>>A>>B;if(!keep.count(id))continue;
   bool skip=false;
   for(int i=0;i<8;i++)for(int j=0;j<i;j++)if(done.count({id,i*8+j})&&done.count({id,j*8+i}))skip=true;
   if(skip)continue;
   total++;
   int scores=0;
   bool ok[8][8]={};
   V va=parse(A),vb=parse(B);
   for(int i=0;i<8;i++)for(int j=0;j<8;j++)if(i!=j){
     Model m(va,vb,i,j);Model::Proof proof;
     if(m.find(proof)){
       o<<id<<" "<<i<<" "<<j<<" "<<proof.cost<<" "<<proof.choice;
       for(int q:proof.stars)o<<" "<<q;
       o<<"\n";
       scores++;ok[i][j]=true;
     }
     branches+=m.branches;
     if(done.count({id,i*8+j})&&!ok[i][j])check++;
   }
   bool b=false;for(int i=0;i<8;i++)for(int j=0;j<i;j++)b|=ok[i][j]&&ok[j][i];
   for(int k=0;k<8;k++)for(int i=0;i<8;i++)for(int j=0;j<8;j++)ok[i][j]|=(ok[i][k]&&ok[k][j]);
   bool c=false;for(int i=0;i<8;i++)c|=ok[i][i];
   if(c)cyc++;if(b)both++;if(scores)one++;
  }
  cout<<n<<" cases="<<total<<" both="<<both<<" cycle="<<cyc<<" one="<<one<<" search="<<branches<<" missing prior="<<check<<"\n";
 }
}
