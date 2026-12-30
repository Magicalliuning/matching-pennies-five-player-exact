from pathlib import Path
import csv,sys,subprocess,tempfile,shutil
root=Path(__file__).resolve().parent
previous=root.parent.parent/'rewiring'
here=Path(tempfile.mkdtemp(prefix='bias-orders-'))
print('Recomputing in',here)
d=here
shutil.copyfile(previous/'list.csv',here/'list.csv')
for source in [previous/'catalog/gates.cpp',previous/'catalog/transversal.cpp',root/'full.cpp',root/'selective.cpp']:
 subprocess.run(['g++','-O3','-std=c++20',str(source),'-o',source.stem],cwd=d,check=True)
 subprocess.run(['./'+source.stem],cwd=d,check=True)
ns='OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight'
def gate(inputs,m):return '⟨['+','.join(map(str,inputs))+'],'+str(m)+'⟩'
def restricted(v,inputs):return sum(((v>>i)&1)<<k for k,i in enumerate(inputs))
def shifted(H,i,j):
 R=set()
 for v in H:
  if (v>>i)&1 or not ((v>>j)&1):R.add(v);continue
  y=v^(1<<i)^(1<<j)
  R.add(v if y in H else y)
 assert len(R)==len(H)
 return R
def parse(x):
 q=int(x,16)
 return {z for z in range(256)if q>>z&1}
def assign(C):
 inc=[tuple(k for k,c in enumerate(C)if c>>i&1)for i in range(8)]
 E={s for s in inc if len(s)==2}
 orphan=set(range(5))-{k for s in E for k in s}
 while orphan:
  i=min(orphan);orphan.remove(i)
  j=min(orphan) if orphan else (i+1)%5
  orphan.discard(j)
  E.add(tuple(sorted([i,j])))
 return [min(s for s in E if set(v)<=set(s))for v in inc]
def route(H,T,i,j,mode,m,C):
 E=assign(C)
 B=[ [x for x in range(8) if s>>x&1]for s in C]
 if mode<0:
  choice=-mode-1;res=[]
  for A in [H,T]:
   B0=set()
   for x in sorted(A):
    y=x^(1<<i)^(1<<j)
    if not(x>>i&1)and(x>>j&1)and y not in A:
     B0.add(y if choice&1 else x);choice>>=1
    else:B0.add(x)
   res.append(B0)
  H1,T1=res
  assert choice==0
 else:
  H1=shifted(H,i,j) if mode&1 else H
  T1=shifted(T,i,j) if mode&2 else T
 P=[sum(1<<q for q in {restricted(x,R)for x in H1}) for R in B]
 assert all(not ((z>>restricted(y,R))&1)for y in T1 for z,R in zip(P,B))
 assert len(set(E))<=7
 return ''' : Route where
  edge := !['''+', '.join('edge '+str(a)+' '+str(b)+' (by decide)'for a,b in E)+''']
  gate := !['''+', '.join(gate(L,m)for L,m in zip(B,P))+']\n'
def save(name,imports,s):
 (here/(name+'.lean')).write_text(''.join('import '+m+'\n'for m in imports.split())+'\nnamespace '+ns+'\n'+s+'\nend '+ns+'\n')
modules=[]; cases=[]; count=[]
inventory={r['id']:r for r in csv.DictReader((here/'list.csv').open())}
for g in ['path','matching']:
 h=g[0];title=g.title()
 E=[(i,j)for i in range(5)for j in range(i+1,5)if (i,j)not in [(0,1),(0,2)if g=='path'else(2,3)]]
 inc=[[i for i,p in enumerate(E) if j in p]for j in range(5)]
 data={int(l.split()[0]):l.split() for l in (d/(g+'.txt')).read_text().splitlines()}
 D={}
 for l in (d/(g+'-shift.txt')).read_text().splitlines():
  n,i,j,m,c,*v=map(int,l.split())
  D.setdefault(n,{})[i,j]=(m,c,v)
 for l in (d/(g+'-partial.txt')).read_text().splitlines():
  n,i,j,c,q,*v=map(int,l.split())
  D.setdefault(n,{}).setdefault((i,j),(-q-1,c,v))
 proofs=[];labels=[]
 for n,F in sorted(D.items()):
  pairs=sorted((i,j) for i,j in F if i<j and (j,i) in F)
  if not pairs:continue
  row=data[n];H=parse(row[2]);T=parse(row[3]);gs=list(map(int,row[4:]))
  name=h+str(n);labels.append(name)
  record=inventory[name];assert record['routing']=='0' and gs==[int(record['gate'+str(m)]) for m in range(5)]
  i,j=min(pairs,key=lambda ij:sum(len(set(assign(F[a,b][2]))) for a,b in [ij,ij[::-1]]))
  record['higherFirst']=i;record['higherSecond']=j
  pm='def '+name+' : List Gate :=\n  ['+', '.join(gate(L,m)for L,m in zip(inc,gs))+']\n'
  pm+='def up_'+name+route(H,T,i,j,*F[i,j])
  pm+='def down_'+name+route(H,T,j,i,*F[j,i])
  pm+=f'''set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem {name}_order : Bounded {name} :=
  dichotomy {i} {j} up_{name} down_{name}
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)
'''
  proofs.append(pm)
 for k in range(0,len(proofs),6):
  mod='Shift'+title+str(k//6+1)
  save(mod,'ShiftCheck','\n'.join(proofs[k:k+6]))
  modules.append(mod)
 cases.append('def '+g+'Shift : List (List Gate) := ['+', '.join(labels)+']\n')
 for m in range(0,len(labels),18):
  sub=labels[m:m+18]
  cases.append('theorem '+g+'Shift'+str(m)+' : ∀ G∈['+', '.join(sub)+'''], Bounded G := by
  intro G h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with '''+' | '.join('rfl'for _ in sub)+'\n'+''.join('  · exact '+x+'_order\n'for x in sub))
 if len(labels)>18:
  pieces=['['+', '.join(labels[m:m+18])+']'for m in range(0,len(labels),18)]
  cases.append('theorem '+g+'ShiftAll : ∀ G∈'+g+'Shift, Bounded G := by\n  intro G h\n  rw [show '+g+'Shift = '+' ++ '.join(pieces)+' from rfl] at h\n  simp only [List.mem_append, or_assoc] at h\n  rcases h with '+' | '.join('h'for _ in pieces)+'\n'+''.join('  · exact '+g+'Shift'+str(18*j)+' G h\n'for j in range(len(pieces))))
 count.append(len(labels))
print(count)
save('ShiftAll',' '.join(modules),'\n'.join(cases).replace('[List.mem_append, or_assoc]','[List.mem_append]',1))
(here/'shift-modules').write_text(' '.join(modules)+' ShiftAll')
with (here/'shift-list.csv').open('w')as out:
 w=csv.DictWriter(out,fieldnames=list(next(iter(inventory.values())))+['higherFirst','higherSecond','excluded'],lineterminator='\n')
 w.writeheader()
 for r in inventory.values():
  r['excluded']=int(r['routing']=='1' or 'higherFirst'in r)
  w.writerow(r)

for name in [*(m.name for m in here.glob('*.lean')), 'shift-list.csv']:
 assert (here/name).read_bytes()==(root.parent/name).read_bytes(),name
print("Matched all generated Lean modules and shift-list.csv")
