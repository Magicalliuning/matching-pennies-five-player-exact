from verify_label import *
from collections import defaultdict
import re
ns='OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile'
def module(name,imports,s):
 (folder/(name+'.lean')).write_text(''.join('import '+i+'\n' for i in imports.split())+'\nnamespace '+ns+'\n\n'+s+'\nend '+ns+'\n')
def names():
 L=['p0','p4','p295','m0']
 for n in ['path','matching']:
  for m,s in [('RoutesAll','Cases'),('ShiftAll','Shift'),('CellAll','Cells')]:
   row=re.search(r'def '+n+s+r' : List \(List Gate\) := \[([^\]]*)\]',(folder/(m+'.lean')).read_text())[1]
   L.extend(row.split(', '))
 assert len(L)==len(set(L))==270
 return L
def records(name):
 order=names()
 inc=[tuple(i for i,e in enumerate(edges(name))if v in e)for v in range(5)]
 books={d:frontier(d) for d in [2,3,4]}
 data=defaultdict(list)
 for line in (index/(name+'-rows.txt')).read_text().splitlines():
  z=list(map(int,line.split()));c=tuple(z[:8]);i,k,b=z[-3:]
  A=[sorted(books[len(p)][tuple(c[j]for j in p)])for p in inc]
  seq=tuple((z[8+2*j],z[9+2*j])for j in range(5))
  idx=0
  for j,x in enumerate(seq):idx=idx*len(A[j])+A[j].index(x)
  key=sum(u*3**(7-j) for j,u in enumerate(c))
  tag=order.index(name[0]+str(i))*16+2*k+b
  data[key].append((idx,tag,math.prod(map(len,A))))
 for key,x in data.items():
  assert [i for i,_,_ in sorted(x)]==list(range(x[0][-1]))
 return dict(sorted(data.items()))
def arr(xs):return '!['+','.join(map(str,xs))+']'
def actions(n):
 out=''
 for k,(_,p) in enumerate(autos(edges(n))):
  q=[p.index(i) for i in range(8)]
  out+=f'''def {n}Perm{k} : Perm where
  toFun := {arr(q)}
  invFun := {arr(p)}
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

'''
 out+='def '+n+'Action : Action\n'+''.join('  | '+str(t)+' => '+n+'Perm'+str(t)+'\n' for t in range(k+1))
 return out+'  | _ => Equiv.refl _\n'
def tape(data):
 seq=list(data.items())
 def fold(s):
  if len(s)==0:return '0'
  if len(s)==1:return str(sum(t<<(16*i) for i,t,_ in s[0][1]))
  i=len(s)//2
  return '(if n < '+str(s[i][0])+' then '+fold(s[:i])+' else '+fold(s[i:])+')'
 return fold(seq)
def segment(name,a,b,D,tag):
 tapePart={i:d for i,d in D.items() if a<=i<b}
 sym=name.title()+'Range'+tag
 f=name+'Tape'+tag
 s='def '+f+' : Tape := fun '+('n'if len(tapePart)>1 else '_')+' => '+tape(tapePart)+'\n\n'
 s+='set_option maxRecDepth 10000 in\nset_option maxHeartbeats 16000000 in\n'
 s+='theorem '+name+'Range'+tag+' : Checked '+name+' '+str(a)+' '+str(b)+' :=\n  segment (t:='+f+') (act:='+name+'Action) (by decide)\n'
 module(sym,'RouteAct',s)
 return sym
if __name__=='__main__':
 module('RouteAct','RouteScan',actions('path')+'\n'+actions('matching'))
