#include <bits/stdc++.h>
using namespace std;
using V=vector<int>;using edge=pair<int,int>;
int N,D;vector<edge>E;int pc(int a){return __builtin_popcount(a);}
struct Sample{V H,T;int m;};
int val[5][1024];
int mem[1024];
void setup(int M){
 N=M;D=(1<<N);
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++) if(i||j!=1) E.emplace_back(i,j);
 if(N==10)E.emplace_back(0,1);
 for(int v=0;v<5;v++)for(int z=0;z<D;z++){
   int j=0;
   for(int k=0;k<N;k++)if(E[k].first==v||E[k].second==v)val[v][z]|=((z>>k)&1)<<j++;
 }
 for(int z=0;z<D;z++)mem[z]=pc(z);
}
bool make(const Sample&s,int bound,int&weight,V*answer=nullptr){
 if(s.H.empty()||s.T.empty())return true;
 bool hits[1024]={};V cuts,T;
 for(int x:s.H)for(int y:s.T){
  int b=x^y;
  if(mem[b]<3)return false;
  if(!hits[b]){hits[b]=1;T.push_back(b);}
 }
 sort(T.begin(),T.end(),[](int a,int b){return mem[a]<mem[b];});
 for(int x=1;x<(1<<s.m);x++){
  bool ok=true;
  for(int y:T)if(!(x&y)){ok=false;break;}
  if(!ok)continue;
  for(int u:cuts)if((x&u)==u){ok=false;break;}
  if(ok)cuts.push_back(x);
 }
 sort(cuts.begin(),cuts.end(),[](int a,int b){return mem[a]<mem[b];});
 int C[5];
 auto rec=[&](auto&&self,int k,int i,int A,int B,int l)->bool{
   if(k==5){
    int e=0,t=0;
    for(int j=0;j<5;j++)for(int u=0;u<j;u++)if(C[j]&C[u]){e++;t|=(1<<j)|(1<<u);}
    if(e+(6-mem[t])/2<=bound){if(answer)answer->assign(C,C+5);weight=e;return true;}
    return false;
   }
   for(int j=i;j<(int)cuts.size();j++){
    int q=cuts[j];
    if(mem[q]*(5-k)+l>2*s.m)break;
    if(q&B)continue;
    C[k]=q;
    if(self(self,k+1,j,A|q,B|(A&q),l+mem[q]))return true;
   }
   return false;
 };
 return rec(rec,0,0,0,0,0);
}
Sample merge2(const Sample&s,int i,int j,int a,int b){
 Sample r;r.m=s.m-1;
 auto go=[&](const V&X,V&Y){for(int x:X){
  int u=((x>>i)&1)+2*((x>>j)&1);
  if(u!=a&&u!=b)continue;
  int v=(x&((1<<j)-1))|((x>>(j+1))<<j);
  Y.push_back((v&~(1<<i))|((u==a)<<i));
 }};
 go(s.H,r.H);go(s.T,r.T);return r;
}

struct Node{
 int i=-1,j=-1;V leaf;array<int,5> sub{};int typ=0;
};
vector<Node> P;int bound=8;
bool gate(const Sample&s,int i,int j){
 for(int x:s.H)for(int y:s.T){
  int f=x^y;if(mem[f]==3&&(f>>i&1)&&(f>>j&1))return false;
 }
 return true;
}
int add(Node n){P.push_back(n);return P.size()-1;}
int solve(const Sample&s,int depth,const V&map){
 int weight=0;V cut;
 if(make(s,bound,weight,&cut)){
   Node n;
   if(cut.empty())cut.assign(5,0);
   for(int x:cut){
     int a=0;for(int j=0;j<s.m;j++)if(x>>j&1)a|=1<<map[j];
     n.leaf.push_back(a);
   }
   return add(n);
 }
 if(depth<1)return -1;
 int mark=P.size();
 for(int i=0;i<s.m;i++)for(int j=i+1;j<s.m;j++){
  if(!gate(s,i,j))continue;
  Node n;n.i=map[i];n.j=map[j];
  int q=0;
  for(auto [a,b]:array<edge,5>{{{3,0},{2,0},{3,1},{1,0},{3,2}}}){
   auto z=merge2(s,i,j,a,b);
   V M=map;M.erase(M.begin()+j);
   if((a^b)==2)M[i]=map[j];
   int p=solve(z,depth-1,M);
   if(p<0)break;
   n.sub[q++]=p;
  }
  if(q==5)return add(n);
  P.resize(mark);
 }
 return -1;
}
string expr(int p){
 Node n=P[p];
 if(n.i==-1){string s="(.wire";for(int a:n.leaf)s+=" "+to_string(a);return s+")";}
 string z="(.merge "+to_string(n.i)+" "+to_string(n.j);for(int k:n.sub)z+=" "+expr(k);return z+")";
}
string valmask(const V&H){
 string str;
 for(int j=0;j<1024;j+=4){
  int v=0;
  for(int a=0;a<4;a++)if(find(H.begin(),H.end(),(j+a)&(D-1))!=H.end())v|=(1<<a);
  str+="0123456789abcdef"[v];
 }
 reverse(str.begin(),str.end());return "0x"+str;
}
string prove(const Sample&s,int depth){
 for(int k=0;k<=depth;k++){
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
   if(!gate(s,i,j))continue;
   auto v=merge2(s,i,j,3,0);V M;for(int l=0;l<N;l++)if(l!=j)M.push_back(l);
   P.clear();int p=solve(v,k,M);
   if(p>=0)return to_string(i)+" "+to_string(j)+" "+expr(p);
  }
 }
 return "";
}
int main(int argc,char**argv){
 setup(atoi(argv[1]));int stop=atoi(argv[2]),depth=atoi(argv[3]);int target=argc<5?-1:atoi(argv[4]);bound=N-1;
 string file=(N==10?"atlasB":"atlas")+to_string(N)+".txt";
 ifstream f(file);string line;int cnt=0,miss=0;map<int,int>sizes;V chosen;
 ofstream out("cover"+to_string(N)+".txt");
 while(getline(f,line)){
  istringstream ss(line);int id,a[5],b[5];string colors;ss>>id>>colors;
  if(target>=0&&count(colors.begin(),colors.end(),'0')!=target)continue;
  for(int i=0;i<5;i++)ss>>a[i]>>b[i];
  Sample s;s.m=N;
  for(int x=0;x<D;x++){
   bool h=1,t=1;for(int i=0;i<5;i++){h&=a[i]>>val[i][x]&1;t&=!(b[i]>>val[i][x]&1);}
   if(h)s.H.push_back(x);
   if(t)s.T.push_back(x);
  }
  string proof=prove(s,depth);
  if(proof.empty()){miss++;out<<id<<" *\n";continue;}
  sizes[P.size()]++;
  out<<id<<" "<<proof<<"\n";
  if(++cnt==stop)break;
 }
 cout<<"success "<<cnt<<" failed "<<miss<<endl;
 for(auto [n,v]:sizes)cout<<n<<":"<<v<<" ";
 cout<<endl;
}
