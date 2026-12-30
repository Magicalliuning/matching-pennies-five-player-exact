from pathlib import Path
from collections import Counter
import re
w=Path(__file__).parent
ns='OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks'
d=w/'scan/inputs'
def row(r):
 return '⟨'+','.join('('+a+','+b+')'for a,b in zip(r[2:12:2],r[3:12:2]))+'⟩'
def save(modname,imports,s):
 (w/(modname+'.lean')).write_text(''.join('import '+n+'\n'for n in imports.split())+'\nnamespace '+ns+'\n\nset_option exponentiation.threshold 1100\nset_option maxRecDepth 16000\nset_option maxHeartbeats 18000000\n\n'+s+'\nend '+ns+'\n')
def gen(k):
 rows=[l.split()for l in (d/('atlas9.txt'if k==9 else 'atlasB10.txt')).read_text().splitlines()]
 proofs=(d/('cover'+str(k)+'.txt')).read_text().splitlines()
 assert len(rows)==len(proofs)
 init=[q for q,l in enumerate(proofs)if '*' not in l][:200]
 ids=set(init)
 target='nine' if k==9 else 'ten'
 title=target.title()
 raw=[]
 for l in (d/f'groups{k}.txt').read_text().splitlines():
  i,j,a,b,c,e,f,H,T,*ix=l.split()
  nums=[int(t)for t in ix if int(t)not in init]
  if not nums:continue
  if k==9:H,T=[hex(int(x,16)*(1+(1<<512)))for x in (H,T)]
  assert not any(t in ids for t in nums)
  ids.update(nums)
  r='⟨⟨'+','.join([i,j,H,T,f'.wire {a} {b} {c} {e} {f}'])+'⟩,[\n    '+',\n    '.join(row(rows[t])for t in nums)+']⟩'
  raw.append((r,len(nums),len(nums)+1.5))
 deep=[]
 for q,l in enumerate(proofs):
  if q in ids or '*' in l:continue
  _,i,j,p=l.split(maxsplit=3)
  assert '.merge' in p
  ids.add(q)
  deep.append(('⟨'+','.join([row(rows[q]),i,j,p])+'⟩',1,1+0.85*p.count('.wire')))
 assert ids==set(q for q,l in enumerate(proofs)if '*' not in l)
 packs=[];counts=[]
 def batch(L,t):
  v=[];ct=0
  for r in L:
   if ct+r[2]>t and v:yield v;v=[];ct=0
   v.append(r);ct+=r[2]
  if v:yield v
 for a,L,threshold in [('Group',raw,355),('Branch',deep,400)]:
  for n,B in enumerate(batch(L,threshold)):
   size=sum(b[1] for b in B)
   sfx=a+str(n).zfill(3)
   nm=target+sfx;mod=title+sfx
   xr='List (Bundle × List Tuple)' if a=='Group' else 'List Test'
   head=f'def {nm} : {xr} := [\n  '+',\n  '.join(b[0]for b in B)+']\n\n'
   z=nm+'Rows'
   if a=='Group':
    arr=nm+'.flatMap Prod.snd'
    term='many (G:='+nm+') present'+str(k)+' (by decide)'
   else:
    arr=nm+'.map Test.r'
    term='direct (accept (A:='+nm+') (by decide))'
   head+=f'def {z} : List Tuple := {arr}\n\ntheorem {nm}_ok : Good {target} {z} :=\n  {term}\n\ntheorem {nm}_count : {z}.length={size} := by decide\n'
   save(mod,'MaskBuckets',head);packs.append((mod,nm,z,size));counts.append(size)
 start=target+'First'
 final='def '+start+'Rows : List Tuple := '+start+'.map Test.r\n'
 final+='theorem '+start+'_good : Good '+target+' '+start+'Rows := direct '+start+'_ok\n'
 final+='theorem '+start+'_count : '+start+'Rows.length=200 := by decide\n\n'
 def joinseq(S,n):
  if len(S)==1:
   a,b,c,y=S[0];return c, (b+'_good'if b==start else b+'_ok'),b+'_count',y
  t=len(S)//2
  l,r=joinseq(S[:t],n+'L'),joinseq(S[t:],n+'R')
  nonlocal final
  m=target+'Set'+n;ln=l[3]+r[3]
  final+=f'''def {m} : List Tuple := {l[0]} ++ {r[0]}
theorem {m}_ok : Good {target} {m} := link {l[1]} {r[1]}
theorem {m}_count : {m}.length={ln} := by
  rw [{m},List.length_append,{l[2]},{r[2]}]

'''
  return m,m+'_ok',m+'_count',ln
 v=joinseq([('',start,start+'Rows',200)]+packs,'')
 fm=title+'Set'
 save(fm,title+'First '+' '.join(p[0]for p in packs),final)
 (w/('part'+str(k)+'-modules')).write_text(' '.join(p[0]for p in packs)+' '+fm+'\n')
 print(k,len(raw),len(deep),len(packs),v,Counter(x[0][len(title)] for x in packs))
 return packs
gen(9)
