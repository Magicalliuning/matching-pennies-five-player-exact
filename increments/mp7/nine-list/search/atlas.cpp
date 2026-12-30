#include <bits/stdc++.h>
using namespace std;
using J=array<int,10>;using v5=array<int,5>;
using Bit=bitset<1024>;using Item=pair<int,int>;
struct Choice{Bit h,t;int a,b;};
int N=9,D,C;
vector<Item> E;
vector<int> inc[5],pool[5];
vector<Choice> book[5][81];
vector<pair<J,bool>> sx;
int pos[5][1024];
int mask[5]={};
int id(int v,int i){int k=0,j=0;for(int e:inc[i])k|=(v>>e&1)<<j++;return k;}
int lab[10];
long long hist[14][11]{};
long long allcounts[14];
void add(int stage){int u=count(lab,lab+N,0);hist[stage][u]++;allcounts[stage]++;}
bool forced4(int f){
 for(int i=0;i<5;i++)for(int j=0;j<i;j++)if(__builtin_popcount(f&mask[i])>=2&&__builtin_popcount(f&mask[j])>=2){
   int n=0;
   for(int k=0;k<5;k++)if(k!=i&&k!=j&&(f&mask[k]&mask[i])&&(f&mask[k]&mask[j]))n++;
   if(n>=2)return true;
 }
 return false;
}
bool mixed(int f,int t){
 for(int j=0;j<N;j++)if(lab[j]){
   auto[a,b]=E[j];
   if((mask[a]&f)&&(mask[b]&f)&&(mask[a]&t)&&(mask[b]&t))return true;
 }
 return false;
}
struct Profile {Item data[5];};
Profile cur;
ofstream out;
int cnt=0;
vector<int> signs;
int keys[5];
bool coincident=false;

using R=array<int,10>;
struct Sym{int vv[5],word[5][16];bool dual;};
vector<Sym> syms;
void initSyms(){
 v5 pi{0,1,2,3,4};
 do{
  vector<int> map;
  bool ok=1;
  for(int j=0;j<N;j++){
   auto [x,y]=E[j];int i=pi[x],k=pi[y];if(i>k)swap(i,k);
   int nd=find(E.begin(),E.end(),Item{i,k})-E.begin();
   if(nd==N){ok=0;break;}map.push_back(nd);
  }
  if(!ok)continue;
  for(int f=0;f<2;f++){
   Sym S;S.dual=f;
   for(int r=0;r<5;r++){
    S.vv[r]=pi[r];int d=inc[r].size();
    for(int a=0;a<(1<<d);a++){
     int nm=0;
     for(int k=0;k<d;k++){
       int e=map[inc[r][k]];
       int u=find(inc[pi[r]].begin(),inc[pi[r]].end(),e)-inc[pi[r]].begin();
       nm|=(((a>>k&1)^f)<<u);
     }
     S.word[r][a]=nm;
    }
   }
   syms.push_back(S);
  }
 }while(next_permutation(pi.begin(),pi.end()));
}
R image(const R&r,const Sym&y){
 R p{};
 for(int i=0;i<5;i++)for(int c=0;c<2;c++){
  int M=r[2*y.vv[i]+(c^y.dual)];
  for(int x=0;x<(1<<inc[i].size());x++)p[2*i+c]|=(((M>>y.word[i][x])&1)^y.dual)<<x;
 }
 return p;
}
int direction(const R&r){
 for(auto&s:syms)if(image(r,s)<r)return 0;return 1;
}
int rowhash(const Item&r){return (r.first*17+r.second);}
map<array<int,10>,int>classmap;
vector<R>profiles;
int covercount[11];
vector<R>seeds;
void process(int v,Bit H,Bit T){
 if(v<5){
  for(auto&x:book[v][keys[v]]){
    cur.data[v]={x.a,x.b};process(v+1,H&x.h,T&x.t);
  }return;
 }
 add(0);
 int h=0,t=0;
 for(int i=0;i<N;i++)if(lab[i]==1)h|=1<<i;else if(lab[i]==2)t|=1<<i;
 if(forced4(h)||forced4(t)||mixed(h,t))return;
 add(1);
 R a;
 for(int i=0;i<5;i++){a[2*i]=cur.data[i].first;a[2*i+1]=cur.data[i].second;}
 bool chosen=false;
 R least=a;
 for(auto &q:syms){auto im=image(a,q); if(im<least)least=im;}
 if(!classmap.count(least)){
  int idx=cnt++;classmap[least]=idx;profiles.push_back(a);
  out<<idx<<" ";for(int i=0;i<N;i++)out<<lab[i];
  for(int v:a)out<<" "<<v;
  out<<" "<<H.count()<<" "<<T.count()<<endl;
  add(2);
 }
}
vector<int> monos(int k){
 int D=1<<k;vector<int> all;
 for(int g=0;g<(1<<D);g++){
  bool ok=true;
  for(int i=0;i<k;i++){
   int hb=1<<i;bool e=false;
   for(int j=0;j<D;j++)if(!(j&hb)){
    int a=g>>j&1,b=g>>(j|hb)&1;
    if(a>b)ok=false;
    if(a<b)e=true;
   }
   if(!e)ok=false;
  }
  if(ok)all.push_back(g);
 }
 return all;
}
void generate(int i){
 int k=inc[i].size(),d=1<<k;
 auto m=monos(k);vector<Item>B[81];
 for(int h:m)for(int t:m)if((h&t)==h){
  int key=0,r=1;bool ok=true;
  for(int j=0;j<k;j++){
    int b=1<<j;bool has=false;
    for(int x=0;x<d;x++)if(!(x&b)&&(h>>(x+b)&1)&&!(t>>x&1))has=true;
    if(!has)ok=false;
    key+=r*(!(h>>(d-1-b)&1)+2*(t>>b&1));r*=3;
  }
  if(!ok)continue;
  bool dominated=false;
  for(auto[a,b]:B[key])if((a&h)==h&&(b&t)==b)dominated=true;
  if(dominated)continue;
  erase_if(B[key],[=](Item A){return (h&A.first)==A.first&&(t&A.second)==t;});
  B[key].emplace_back(h,t);
 }
 for(int j=0;j<D;j++)pos[i][j]=id(j,i);
 for(int a=0;a<81;a++)for(auto[h,g]:B[a]){
  Choice x;x.a=h;x.b=g;
  for(int j=0;j<D;j++){x.h[j]=h>>pos[i][j]&1;x.t[j]=!(g>>pos[i][j]&1);}
  book[i][a].push_back(x);
 }
}
int main(int argc,char**argv){
 N=argc>1?atoi(argv[1]):9;
 D=1<<N;
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)if(N==10||i||j!=1){
   int k=E.size();inc[i].push_back(k);inc[j].push_back(k);
   mask[i]|=1<<k;mask[j]|=1<<k;E.emplace_back(i,j);
 }
 for(int i=0;i<5;i++)generate(i);
 v5 perm{0,1,2,3,4};
 do{
  J P{};bool ok=true;
  for(int i=0;i<N;i++){
    auto[a,b]=E[i];int x=perm[a],y=perm[b];if(x>y)swap(x,y);
    int dest=find(E.begin(),E.end(),Item{x,y})-E.begin();if(dest==N)ok=false;
    P[i]=dest;
  }
  if(ok)for(bool b:{false,true})sx.emplace_back(P,b);
 }while(next_permutation(perm.begin(),perm.end()));
 initSyms();out.open("atlas"+to_string(N)+".txt");cout<<unitbuf;
 int limit=1;for(int i=0;i<N;i++)limit*=3;
 for(int a=0;a<limit;a++){
  int b=a;for(int i=0;i<N;i++)lab[i]=b%3,b/=3;
  bool ok=true;
  for(int i=0;i<5;i++){
   int c=1;keys[i]=0;
   for(int j:inc[i])keys[i]+=c*lab[j],c*=3;
   if(book[i][keys[i]].empty())ok=false;
  }
  if(!ok)continue;
  if(argc>2 && count(lab,lab+N,0)>atoi(argv[2]))continue;
  for(auto &[P,flip]:sx){
   int value=0;
   for(int i=N-1;i>=0;i--){
    int l=lab[P[i]];
    value=3*value+((flip&&l)?3-l:l);
   }
   if(value<a){ok=false;break;}
  }
  if(!ok)continue;
  size_t sz=1;
  for(int i=0;i<5;i++)sz*=book[i][keys[i]].size();
  if(sz>2000000){cout<<"large key "<<a<<" size "<<sz<<endl;continue;}
  Bit A;A.set();process(0,A,A);
 }
 for(int i=0;i<3;i++){cout<<i<<" "<<allcounts[i]<<" ";for(int j=0;j<=10;j++)if(hist[i][j])cout<<j<<":"<<hist[i][j]<<" ";cout<<endl;}
}
