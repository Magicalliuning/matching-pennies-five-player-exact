#include <bits/stdc++.h>
using namespace std;

// Candidate generator for the two eight-edge graphs on five vertices.
static vector<uint16_t> gen_mono_essential(int d) {
    int N = 1 << d;
    vector<uint16_t> ge_mask(N, 0);
    for (int x = 0; x < N; ++x) {
        uint16_t m = 0;
        for (int y = 0; y < N; ++y) if ((x & y) == x) m |= (1u << y);
        ge_mask[x] = m;
    }
    set<uint16_t> funcs;
    auto rec = [&](auto& self, int idx, uint16_t cur) -> void {
        if (cur != 0 && cur != (uint16_t)((1 << N) - 1)) funcs.insert(cur);
        for (int x = idx; x < N; ++x) {
            if ((cur >> x) & 1 || x == 0) continue;
            self(self, x + 1, cur | ge_mask[x]);
        }
    };
    rec(rec, 1, 0);
    vector<uint16_t> res;
    for (uint16_t f : funcs) {
        bool ok = true;
        for (int b = 0; b < d; ++b) {
            int bit = 1 << b; bool dep = false;
            for (int x = 0; x < N; ++x)
                if (!(x & bit) && !((f >> x) & 1) && ((f >> (x | bit)) & 1)) { dep = true; break; }
            if (!dep) { ok = false; break; }
        }
        if (ok) res.push_back(f);
    }
    return res;
}

template<int W>
struct BitSet {
    array<uint64_t, W> w{};
    bool empty() const { for (int i = 0; i < W; ++i) if (w[i]) return false; return true; }
    void set_all(int M) { for (int i = 0; i < W; ++i) w[i] = ~0ULL; int rem = M % 64; if (rem) w[W - 1] = (1ULL << rem) - 1; }
    BitSet operator&(const BitSet& o) const { BitSet r; for (int i = 0; i < W; ++i) r.w[i] = w[i] & o.w[i]; return r; }
    bool subset_of(const BitSet& o) const { for (int i = 0; i < W; ++i) if ((w[i] & o.w[i]) != w[i]) return false; return true; }
    bool operator<(const BitSet& o) const { return w < o.w; }
};

static bool has_mono_c4(int n_v, const vector<pair<int,int>>& edges, const string& et, char col) {
    int adj[8]{};
    for (size_t e = 0; e < edges.size(); ++e) {
        if (et[e] == col) {
            adj[edges[e].first] |= (1 << edges[e].second);
            adj[edges[e].second] |= (1 << edges[e].first);
        }
    }
    for (int a = 0; a < n_v; ++a)
      for (int b = a + 1; b < n_v; ++b)
        for (int c = b + 1; c < n_v; ++c)
          for (int d = c + 1; d < n_v; ++d) {
              if (((adj[a]>>b)&1) && ((adj[b]>>c)&1) && ((adj[c]>>d)&1) && ((adj[d]>>a)&1)) return true;
              if (((adj[a]>>b)&1) && ((adj[b]>>d)&1) && ((adj[d]>>c)&1) && ((adj[c]>>a)&1)) return true;
              if (((adj[a]>>c)&1) && ((adj[c]>>b)&1) && ((adj[b]>>d)&1) && ((adj[d]>>a)&1)) return true;
          }
    return false;
}

static bool has_m2m_forced(int n_v, const vector<pair<int,int>>& edges, const vector<int> inc[], const string& et) {
    vector<bool> mixed(n_v, false);
    for (int i = 0; i < n_v; ++i) {
        bool hA = false, hB = false;
        for (int e : inc[i]) { if (et[e] == 'A') hA = true; if (et[e] == 'B') hB = true; }
        mixed[i] = hA && hB;
    }
    for (size_t e = 0; e < edges.size(); ++e) {
        if ((et[e] == 'A' || et[e] == 'B') && mixed[edges[e].first] && mixed[edges[e].second]) return true;
    }
    return false;
}

using BS=BitSet<4>;
struct Entry {
 BS h,t;
 bool operator==(const Entry&o)const{return h.w==o.h.w&&t.w==o.t.w;}
 bool operator<(const Entry&o)const{return h.w!=o.h.w?h.w<o.h.w:t.w<o.t.w;}
 int pop()const{int r=0;for(int i=0;i<4;i++)r+=__builtin_popcountll(h.w[i])+__builtin_popcountll(t.w[i]);return r;}
 bool sub(const Entry&o)const{return h.subset_of(o.h)&&t.subset_of(o.t);}
};
struct Hash {
 size_t operator()(const Entry&e)const{
  uint64_t a=0x947f05bee921d9b1ULL;
  for(int i=0;i<4;i++){a=(a^e.h.w[i])*0xfe9ce86fc3f99fd3ULL;a=(a^e.t.w[i])*0xc2b2ae3d27d4eb4fULL; a^=a>>29;}
  return a;
 }
};
inline bool get(const BS&A,int v){return (A.w[v/64]>>(v%64))&1;}
inline void put(BS&A,int v){A.w[v/64]|=1ULL<<(v%64);}
template<class F> void each(const BS&A,F f){
 for(int i=0;i<4;i++) for(auto w=A.w[i];w;w&=w-1) f(i*64+__builtin_ctzll(w));
}
string hexBS(BS x){
 ostringstream o;
 for(int i=3;i>=0;i--)o<<hex<<setfill('0')<<setw(16)<<x.w[i];
 return o.str();
}
struct Row {int gate;BS h,t;};
using Gates=array<int,5>;
struct Record {Entry masks;Gates f;int flags;};
using Perm=array<int,256>;
Entry permute(const Entry&e,const Perm&p,bool flip){
 Entry r{};
 each(flip?e.t:e.h,[&](int s){put(r.h,p[s]);});
 each(flip?e.h:e.t,[&](int s){put(r.t,p[s]);});
 return r;
}
int main(){
 cout<<unitbuf;
 for(int graph=0;graph<2;graph++){
  string name=graph?"matching":"path";
  vector<pair<int,int>> edges;vector<int> inc[5];int incs[5]={};
  for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){
    if((i==0&&j==1)||(graph?(i==2&&j==3):(i==0&&j==2)))continue;
    int k=edges.size();
    inc[i].push_back(k);inc[j].push_back(k);
    incs[i]|=1<<k;incs[j]|=1<<k;edges.push_back({i,j});
  }
  vector<pair<Perm,bool>> syms;
  array<int,5> pi{0,1,2,3,4};
  do{
    int m[8];bool ok=true;
    for(int j=0;j<8;j++){
      auto [a,b]=edges[j];int v=pi[a],u=pi[b];if(v>u)swap(v,u);
      m[j]=find(edges.begin(),edges.end(),pair<int,int>{v,u})-edges.begin();
      if(m[j]==8){ok=false;break;}
    }
    if(!ok)continue;
    for(int f:{0,1}){
      Perm p{};
      for(int v=0;v<256;v++){
        int u=f*255;for(int j=0;j<8;j++)if(v>>j&1)u^=1<<m[j];p[v]=u;
      }
      syms.emplace_back(p,f);
    }
  }while(next_permutation(pi.begin(),pi.end()));
  array<vector<Row>,5> rows;
  int proj[5][256];BS low[8],high[8];
  for(int e=0;e<8;e++)for(int s=0;s<256;s++)put(((s>>e)&1)?high[e]:low[e],s);
  int tot=1;
  for(int i=0;i<5;i++){
    for(int v=0;v<256;v++){
      int x=0,j=0;for(int e:inc[i]){x|=((v>>e)&1)<<j;j++;}
      proj[i][v]=x;
    }
    for(int g:gen_mono_essential(inc[i].size())){
      Row r{};r.gate=g;
      for(int v=0;v<256;v++)put(((g>>proj[i][v])&1)?r.h:r.t,v);
      rows[i].push_back(r);
    }
    tot*=rows[i].size();
  }
  cout<<name<<" tuples="<<tot<<" sym="<<syms.size()<<"\n";
  unordered_set<Entry,Hash> seen;seen.reserve(400000);
  vector<Record> unique;
  Gates f{};long long raw[10]={};
  auto rec=[&](auto&&self,int i,Entry cur)->void{
    if(i<5){
       for(auto&row:rows[i]){
         f[i]=row.gate;
         self(self,i+1,{cur.h&row.h,cur.t&row.t});
       }
       return;
    }
    raw[0]++;
    if(cur.h.empty()||cur.t.empty())return;
    int hp=255,tp=255;
    each(cur.h,[&](int v){hp&=v;});each(cur.t,[&](int v){tp&=~v;});
    if(hp&tp)return;
    raw[1]++;
    int hd=0,td=0;
    each(cur.h,[&](int v){for(int j=0;j<8;j++)if(!get(cur.h,v^(1<<j)))hd|=1<<j;});
    each(cur.t,[&](int v){for(int j=0;j<8;j++)if(!get(cur.t,v^(1<<j)))td|=1<<j;});
    if(hd!=255||td!=255)return;
    raw[2]++;
    if(seen.count(cur))return;
    for(auto&[p,b]:syms)seen.insert(permute(cur,p,b));
    bool alone=true,adjFree=false,sat=true,allPivot=true;
    for(int j=0;j<5;j++){
      int hits=0;
      each(cur.h,[&](int x){each(cur.t,[&](int y){
        int m=incs[j]&x&~y;
        if(m && !(m&(m-1))) hits|=m;
      });});
      alone &= hits==incs[j];
      adjFree|=__builtin_popcount(incs[j]&~(hp|tp))>=2;
      for(int c=0;c<2;c++){
        bool poss[16]={};
        const auto&own=c?cur.h:cur.t;
        const auto&opp=c?cur.t:cur.h;
        each(own,[&](int x){poss[proj[j][x]]=true;});
        for(int w=0;w<256;w++)if((w&incs[j])==w&&!poss[proj[j][w]]){
          if(c?(hp&incs[j]&~w):(tp&incs[j]&w))continue;
          bool compatible=true;
          each(opp,[&](int y){if(!(c?(w&~y&incs[j]):(y&~w&incs[j])))compatible=false;});
          if(compatible)sat=false;
        }
      }
    }
    for(int d=0;d<8;d++) for(int c=0;c<2;c++){
      int pivots=0;
      each(c?cur.h:cur.t,[&](int x){
         if(((x>>d)&1)!=c)return;
         for(int i : {edges[d].first,edges[d].second}){
           if(((f[i]>>proj[i][x^(1<<d)])&1)!=c)pivots|=(c?x:~x)&~incs[i]&255;
         }
      });
      if((pivots|(1<<d))!=255)allPivot=false;
    }
    string ty;for(int e=0;e<8;e++)ty+=hp>>e&1?'A':tp>>e&1?'B':'F';
    bool cold=!has_mono_c4(5,edges,ty,'A')&&!has_mono_c4(5,edges,ty,'B')&&!has_m2m_forced(5,edges,inc,ty);
    int flags=alone+2*adjFree+4*sat+8*allPivot+16*cold;
    unique.push_back({cur,f,flags});
  };
  BS all;all.set_all(256);rec(rec,0,{all,all});
  cout<<"before sym="<<raw[0]<<" nondecode="<<raw[1]<<" essential events="<<raw[2]<<" distinct="<<seen.size()<<" orbits="<<unique.size()<<"\n";
  sort(unique.begin(),unique.end(),[](const Record&a,const Record&b){int u=a.masks.pop(),v=b.masks.pop();return u!=v?u>v:a.masks<b.masks;});
  vector<Entry> maximal;
  ofstream out(name+".txt");
  map<int,int> counts;
  int count=0;
  for(auto&r:unique){
     bool dom=false;
     for(auto&z:maximal)if(r.masks.sub(z)){dom=true;break;}
     if(dom)continue;
     for(auto&[p,b]:syms)maximal.push_back(permute(r.masks,p,b));
     counts[r.flags]++;
     out<<count++<<" "<<r.flags<<" "<<hexBS(r.masks.h)<<" "<<hexBS(r.masks.t);
     for(int a:r.f)out<<" "<<a;
     out<<"\n";
  }
  cout<<"maximal="<<count<<"\n";
  for(auto [f,c]:counts)cout<<f<<"="<<c<<" ";cout<<"\n";
  for(int f:{1,3,7,15,31,23}){
    int n=0;for(auto [i,c]:counts)if((f&i)==f)n+=c;
    cout<<"requires="<<f<<" remain="<<n<<"\n";
  }
 }
}
