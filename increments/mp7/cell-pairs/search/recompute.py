from pathlib import Path
import csv,itertools,re,shutil,tempfile,subprocess
root=Path(__file__).resolve().parent
mp=root.parent.parent
here=Path(tempfile.mkdtemp(prefix='two-patterns-'))
print("Staging in",here)
d=here/'scan/inputs'
d.mkdir(parents=True)
shutil.copyfile(mp/'shift-test/shift-list.csv',here/'shift-list.csv')
for t in [mp/'rewiring/catalog/gates.cpp',mp/'rewiring/catalog/transversal.cpp',
          mp/'shift-test/search/full.cpp',mp/'shift-test/search/selective.cpp',
          root/'buckets.cpp',root/'nested.cpp']:
 subprocess.run(['g++','-O3','-std=c++20',str(t),'-o',t.stem],cwd=d,check=True)
 subprocess.run(['./'+t.stem]+(['2'] if t.stem=='nested' else []),cwd=d,check=True)
ns='OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight'
def save(name,imports,s):
 (here/(name+'.lean')).write_text(''.join('import '+m+'\n'for m in imports.split())+'\nnamespace '+ns+'\nopen Cell (reduce)\n'+s+'\nend '+ns+'\n')
def gate(L,m):return '⟨['+','.join(map(str,L))+'],'+str(m)+'⟩'
def index(x,L):return sum(((x>>j)&1)<<i for i,j in enumerate(L))
def parse(x):
 q=int(x,16)
 return {z for z in range(256) if q>>z&1}
def assign(C):
 inc=[tuple(k for k,c in enumerate(C)if c>>i&1)for i in range(8)]
 E={s for s in inc if len(s)==2}
 orphan=set(range(5))-{k for s in E for k in s}
 while orphan:
  i=min(orphan);orphan.remove(i)
  j=min(orphan) if orphan else (i+1)%5
  orphan.discard(j);E.add(tuple(sorted([i,j])))
 return [min(s for s in E if set(v)<=set(s))for v in inc]
def shift(H,i,j):
 return {x^(1<<i)^(1<<j) if not x>>i&1 and x>>j&1 and x^(1<<i)^(1<<j) not in H else x for x in H}
def desc(X,i,j,a,b):
 # Compress the i,j pattern to the selector at i. Coordinate j is free.
 out=set()
 for z in X:
  c=index(z,[i,j])
  if c in [a,b]:
   x=(z&~((1<<i)|(1<<j)))|((c==b)<<i)
   out.update([x,x|1<<j])
 return out
def edges(E):
 return '!['+', '.join('edge '+str(i)+' '+str(j)+' (by decide)'for i,j in E)+']'
def route(tag,H,T,C):
 if not C:
  assert not H or not T
  C=[1]*5
  E=[(0,1)]*8;B=[[] for _ in range(5)]
 else:
  E=assign(C)
  B=[[i for i in range(8)if c>>i&1] for c in C]
  assert len(set(E))<=7
  assert all(i in E[e]for i,b in enumerate(B)for e in b)
 Q=[sum(1<<q for q in {index(x,L)for x in H}) for L in B]
 assert all(not ((q>>index(y,L))&1) for y in T for q,L in zip(Q,B)),(tag,C,len(H),len(T))
 return 'def '+tag+' : Route where\n  edge := '+edges(E)+'\n  gate := !['+', '.join(gate(L,m) for L,m in zip(B,Q))+']\n'
def node(t):
 op=next(t)
 if op=='merge':return (op,int(next(t)),int(next(t)),[node(t)for _ in range(6)])
 if op=='direct':return (op,int(next(t)),[int(next(t))for _ in range(5)])
 if op=='vacant':return (op,)
 if op=='shift':return (op,int(next(t)),int(next(t)),[(int(next(t)),int(next(t)),[int(next(t)) for _ in range(5)])for _ in range(2)])
 assert False,op
pairs=[(3,2),(3,1),(3,0),(2,1),(2,0),(1,0)]
def prove(nm,tag,reduction,H,T,X):
 op=reduction[0]
 decl='';expr=''
 def direct(tag,H,T,C):return route(tag,H,T,C)
 if op=='merge':
  _,i,j,subs=reduction
  names=[]
  for (a,b),z in zip(pairs,subs):
   suffix=tag+str(a)+str(b);names.append('ok_'+suffix)
   decl+=prove(nm,suffix,z,desc(H,i,j,a,b),desc(T,i,j,a,b),f'({X} ∘ reduce {i} {j} {a} {b})')
  expr=f'subcases {i} {j} (by decide) '+' '.join(names)
 elif op=='shift':
  _,i,j,variants=reduction
  for l,(mode,ct,C) in enumerate(variants):
   u,v=(i,j)if l==0 else(j,i)
   decl+=direct('r'+str(l)+tag,shift(H,u,v) if mode&1 else H,shift(T,u,v) if mode&2 else T,C)
  expr=f'''ordered {i} {j} r0{tag} r1{tag}
    (by unfold legal; decide) (by unfold permitted monotest; decide)
    (by unfold legal; decide) (by unfold permitted monotest; decide)'''
 else:
  decl+=direct('r'+tag,H,T,reduction[-1] if op=='direct' else [])
  expr='straightforward r'+tag+' (by unfold legal; decide) (by unfold simple; decide)'
 return decl+f'''set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_{tag} : Valid {nm} {X} :=
  {expr}
'''
nested={}
for row in (d/'nested2.txt').read_text().splitlines():
 t=iter(row.split());num=int(next(t));v=node(t);assert next(t,None)==None;nested[num]=v
inv={s['id']:s for s in csv.DictReader((here/'shift-list.csv').open())}
keys=[];modules=[];pieces=[]
for g in ['path','matching']:
 h=g[0];name=g.title()
 E=[(i,j)for i in range(5)for j in range(i+1,5)if (i,j)not in [(0,1),(0,2)if g=='path'else(2,3)]]
 inc=[[i for i,e in enumerate(E)if j in e]for j in range(5)]
 orig={int(l.split()[0]):l.split() for l in (d/(g+'.txt')).read_text().splitlines()}
 collection={}
 for l in (d/(g+'-buckets.txt')).read_text().splitlines():
  num,diff,x,y,count,*C=map(int,l.split())
  i,j=[k for k in range(8)if diff>>k&1]
  if num not in collection:collection[num]=('merge',i,j,[])
  state=collection[num];assert pairs[len(state[-1])]==(index(x,[i,j]),index(y,[i,j]))
  state[-1].append(('direct',count,C)if count else('vacant',))
 if g=='matching':collection.update(nested)
 assert {h+str(i)for i in collection}=={v for v in inv if v[0]==h and inv[v]['excluded']=='0'}
 result=[];labels=[]
 for num,v in sorted(collection.items()):
  nm=h+str(num);row=orig[num];H=parse(row[2]);T=parse(row[3]);gs=list(map(int,row[4:]))
  assert gs==[int(inv[nm]['gate'+str(t)]) for t in range(5)]
  s='def '+nm+' : List Gate :=\n  ['+', '.join(gate(L,m) for L,m in zip(inc,gs))+']\n'
  _,i,j,sub=v
  inv[nm]['cell_i']=i;inv[nm]['cell_j']=j
  for (a,b),w in zip(pairs,sub):
   if (a,b)not in [(3,0),(2,1)]:continue
   s+=prove(nm,nm+'_'+str(a)+str(b),w,desc(H,i,j,a,b),desc(T,i,j,a,b),f'(reduce {i} {j} {a} {b})')
  s+='theorem '+nm+'_cells : Bounded '+nm+' :=\n  two_cells '+edges(E)+' '+str(i)+' '+str(j)+' (by decide)\n    (by unfold visible; decide) ok_'+nm+'_30 ok_'+nm+'_21\n'
  keys.append(nm);labels.append(nm);result.append(s)
 for j in range(0,len(result),6):
  m='Cell'+name+str(j//6+1)
  save(m,'CellCheck','\n'.join(result[j:j+6]));modules.append(m)
 pieces.append('def '+g+'Cells : List (List Gate) := ['+', '.join(labels)+']\n')
 pieces.append('set_option maxRecDepth 5000 in\nset_option maxHeartbeats 3000000 in\ntheorem '+g+'CellsAll : ∀ G∈'+g+'Cells, Bounded G := by\n  intro G h\n  simp only ['+g+'Cells,List.mem_cons,List.not_mem_nil,or_false] at h\n  rcases h with '+' | '.join('rfl'for _ in labels)+'\n'+''.join('  · exact '+x+'_cells\n'for x in labels))
save('CellAll',' '.join(modules),'\n'.join(pieces))
(here/'cell-modules').write_text(' '.join(modules)+' CellAll')
print(len(keys),'labels',len(modules),'modules')
with (here/'cell-list.csv').open('w')as out:
 w=csv.DictWriter(out,fieldnames=list(next(iter(inv.values())))+['cell_i','cell_j','method'],lineterminator='\n')
 w.writeheader()
 for r in inv.values():
  r['method']='direct' if r['routing']=='1' else 'order' if r['higherFirst']!='' else 'two_patterns'
  r['excluded']=1;w.writerow(r)

for p in [here/'cell-list.csv']+[here/(t+'.lean')for t in modules+['CellAll']]:
 assert p.read_bytes()==(root.parent/p.name).read_bytes(),p.name
print('Verified the CSV and all 21 generated Lean modules')
