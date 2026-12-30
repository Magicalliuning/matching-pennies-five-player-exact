from verify_colours import *
def autos(E):
 for pi in permutations(range(5)):
  e1=[tuple(sorted((pi[i],pi[j])))for i,j in E]
  if sorted(e1)!=E:continue
  p=tuple(E.index(x)for x in e1)
  yield pi,p
def transform(inc,pi,p,b,gate):
 out=[]
 for i,q in enumerate(inc):
  tgt=inc[pi[i]]
  qs=[tgt.index(p[j])for j in q]
  d=len(q)
  m=gate[pi[i]]
  k=0
  for u in range(1<<d):
   y=sum((((u>>t)&1)^b)<<s for t,s in enumerate(qs))
   if (m>>y&1)^b:k|=1<<u
  out.append(k)
 return tuple(out)
def checklocal(name):
 E=edges(name)
 inc=[tuple(i for i,e in enumerate(E)if v in e)for v in range(5)]
 gates=[list(map(int,l.split()[-5:])) for l in (index/(name+'.txt')).read_text().splitlines()]
 syms=list(autos(E))
 D=[[*map(int,l.split())]for l in (index/(name+'-rows.txt')).read_text().splitlines()]
 allrows=[sorted((a,b)for lst in frontier(len(q)).values()for a,b in lst) for q in inc]
 bad=0;good=Counter()
 for row in D:
  i,k,b=row[-3:];pi,p=syms[k]
  t=transform(inc,pi,p,b,gates[i])
  for j,m in enumerate(t):
   h,g=row[8+2*j:10+2*j]
   if h&m!=h or g&m!=m:
    bad+=1
    if bad<=2:print('fail',name,row[:8],i,k,b,j,h,g,m)
    break
  else:good[i]+=1
 assert bad==0
 print(name,'good',sum(good.values()),'sources',len(good),'bad',bad)
if __name__=='__main__':
 for nm in ('path','matching'):checklocal(nm)
