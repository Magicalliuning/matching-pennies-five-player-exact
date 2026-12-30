from pathlib import Path
import itertools,json,re,csv
import tempfile,subprocess,sys,shutil
root=Path(__file__).resolve().parent
D=Path(tempfile.mkdtemp(prefix='rewiring-'))
d=D
print("Recomputing in",D)
for name in ['gates','transversal']:
 subprocess.run(['g++','-std=c++20','-O3',str(root/(name+'.cpp')),'-o',name],check=True,cwd=D)
 subprocess.run(['./'+name],check=True,cwd=D)

head='namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight'
def pack(x,L):return sum(((x>>j)&1)<<i for i,j in enumerate(L))
def gt(L,m):return '⟨['+','.join(map(str,L))+'],'+str(m)+'⟩'
def gate_block(L,H):
 y={pack(x,L)for x in range(256) if H>>x&1}
 return sum(1<<t for t in y)
def code(i,C):
 direct=[e for e,v in enumerate(C)if v>>i&1]
 assert len(direct)<=2
 return tuple(direct)
def assign(C):
 sets={code(i,C)for i in range(8)if len(code(i,C))==2}
 return [min(z for z in sets if set(code(i,C))<=set(z)) for i in range(8)]
def save(name,imports,s):
 (D/(name+'.lean')).write_text(''.join('import '+p+'\n'for p in imports.split())+'\n'+head+'\n'+s+'\nend OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight\n')
def mkcase(name,num,v,c):
 nm=name[0]+str(num)
 O=[(i,j)for i in range(5)for j in range(i+1,5)if (i,j) not in [(0,1),(0,2)if name=='path'else (2,3)]]
 T=[[i for i,e in enumerate(O)if j in e]for j in range(5)]
 H,G=int(v[2],16),int(v[3],16)
 C=list(map(int,c[7:]));assert len(C)==5
 E=assign(C);assert len(set(E))==int(c[1])<=7
 inp=[[i for i in range(8)if S>>i&1]for S in C]
 gates=list(map(int,v[4:]))
 F=[gate_block(l,H)for l in inp]
 for x in range(256):
  row=[(m>>pack(x,l))&1 for l,m in zip(T,gates)]
  assert sum(row)==5 if H>>x&1 else sum(row)<5
  assert sum(row)==0 if G>>x&1 else sum(row)>0
  if H>>x&1 or G>>x&1:
   assert all(((m>>pack(x,l))&1)==(H>>x&1) for l,m in zip(inp,F))
 original='def '+nm+' : List Gate :=\n  ['+', '.join(gt(l,m)for l,m in zip(T,gates))+']\n'
 if num in ({144,181,206,217,266,398}if name=='path'else {497}):
  assert original in (root.parent.parent/'bundle-test/BundleTests.lean').read_text();original=''
 route='def route_'+nm+' : Route where\n  edge := !['+', '.join('edge '+str(i)+' '+str(j)+' (by decide)' for i,j in E)+']\n  gate := !['+', '.join(gt(l,m)for l,m in zip(inp,F))+']\n'
 proof='''set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem '''+nm+'''_rewired : Bounded '''+nm+''' :=
  routed (r:=route_'''+nm+''') (by unfold legal; decide) (by unfold checked follows; decide)
'''
 return original+route+proof, E
allmods=['BundleTests']
pages=[]; stats=[]
with (D/'list.csv').open('w')as file:
 out=csv.writer(file,lineterminator='\n')
 out.writerow(['graph','id','gate0','gate1','gate2','gate3','gate4','four_groups','routing','links','assignments'])
 for name in ['path','matching']:
  S='Path'if name=='path'else'Matching'; ini=name[0]
  F={int(v[0]):v for s in (d/(name+'.txt')).read_text().splitlines()if (v:=s.split())[1]=='31'}
  V={int(v[0]):v for s in (d/(name+'-transverse.txt')).read_text().splitlines()if (v:=s.split())}
  assert set(F)==set(V)
  ins=sorted(i for i,v in V.items()if int(v[1])<8)
  old={144,181,206,217,266,398} if name=='path' else {497}
  assert old<=set(ins)
  stats.append([name,len(F),len(old),len(ins),len(F)-len(ins)])
  proofs=[]
  for i in sorted(F):
   if i in ins:
    t,E=mkcase(name,i,F[i],V[i]);proofs.append(t)
   else:E=[]
   out.writerow([name,ini+str(i),*F[i][4:],int(i in old),int(i in ins),len(set(E))if E else '', ' '.join(str(j)+str(l)for j,l in E)])
  mods=[]
  for i in range(0,len(ins),6):
   fn='Routes'+S+str(i//6+1)
   mods.append(fn)
   save(fn,'RewireCheck BundleTests','\n'+'\n'.join(proofs[i:i+6]))
  allmods+=mods
  ids=[ini+str(i) for i in ins]
  contents='\ndef '+name+'Cases : List (List Gate) := ['+', '.join(ids)+']\n'
  contents+='\ntheorem '+name+'_all : ∀ G∈'+name+'Cases, Bounded G := by\n  intro G h\n  simp only ['+name+'Cases,List.mem_cons,List.not_mem_nil,or_false] at h\n  rcases h with '+' | '.join('rfl'for i in ins)+'\n'+''.join('  · exact '+i+'_rewired\n' for i in ids)
  pages.append(contents)
save('RoutesAll',' '.join(allmods[1:]),'\n'.join(pages))
print(stats)
(D/'route-modules').write_text(' '.join(allmods[1:])+' RoutesAll')

for m in [*(p.name for p in D.glob('*.lean')), 'list.csv']:
 assert (D/m).read_bytes()==(root.parent/m).read_bytes(),m
print("Matched all regenerated route modules and list.csv")
