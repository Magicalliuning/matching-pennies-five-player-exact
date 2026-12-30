from pair_rows import *
from itertools import permutations
import csv
folder=Path(__file__).parent
index=folder/'scan/inputs'
def pack(x,Q):
 return sum(((x>>i)&1)<<j for j,i in enumerate(Q))
@lru_cache(None)
def lift(Q,m):
 return sum(1<<x for x in range(256) if (m>>pack(x,Q))&1)
def auto(E):
 for pi in permutations(range(5)):
  e1=[tuple(sorted((pi[i],pi[j])))for i,j in E]
  if sorted(e1)!=E:continue
  p=tuple(E.index(x)for x in e1)
  yield p
def shifted(M,p,b):
 J=0
 for x in range(256):
  if M>>x&1:J|=1<<(pack(x,p)^(255 if b else 0))
 return J
def loadcatalog(name,inc,E):
 ids=[0,4,295]if name=='path'else[0]
 ids.extend(int(s['id'][1:])for s in csv.DictReader((folder/'cell-list.csv').open())if s['graph']==name)
 a=[tuple(map(int,row.split()[-5:]))for row in (index/(name+'.txt')).read_text().splitlines()]
 L={}
 allones=(1<<256)-1
 for i in ids:
  H,T=allones,allones
  for Q,m in zip(inc,a[i]):
   h=lift(Q,m);H&=h;T&=allones^h
  for k,p in enumerate(auto(E)):
   for b in range(2):
    X,Y=(T,H)if b else(H,T)
    m,n=shifted(X,p,b),shifted(Y,p,b)
    L.setdefault((m,n),(i,k,b))
 return L
def construct(name,inc):
 rows={d:frontier(d)for d in (2,3,4)}
 allones=(1<<256)-1
 for label in product(range(3),repeat=8):
  K=[rows[len(Q)].get(tuple(label[i]for i in Q),[])for Q in inc]
  if not all(K):continue
  for items in product(*K):
   H,T=allones,allones
   for Q,(u,v)in zip(inc,items):H&=lift(Q,u);T&=allones^lift(Q,v)
   yield label,items,H,T
def run(name):
 E=edges(name)
 inc=[tuple(i for i,e in enumerate(E)if v in e)for v in range(5)]
 L=loadcatalog(name,inc,E)
 print(name,'sources',len(L),flush=True)
 C=Counter();Unique=set();bad=[]; reps=[]; used=set()
 for lab,m,h,t in construct(name,inc):
  Unique.add((h,t))
  if (h,t) in L:
   w=L[h,t];C['exact']+=1
  else:
   w=next((w for (H,T),w in L.items() if h&H==h and t&T==t),None)
   if w==None:bad.append((lab,m,h,t)); C['fail']+=1;continue
   C['sub']+=1
  used.add(w[0])
  reps.append([*lab,*(x for pair in m for x in pair),h,t,*w])
 print(name,C,'unique',len(Unique),'used',len(used),'fail',len(bad),flush=True)
 assert not bad
 for v in bad[:4]:print('unresolved',v,flush=True)
 with (index/(name+'-rows.txt')).open('w')as out:
  for r in reps:print(*r,file=out)
if __name__=='__main__':
 for name in ('path','matching'):run(name)
