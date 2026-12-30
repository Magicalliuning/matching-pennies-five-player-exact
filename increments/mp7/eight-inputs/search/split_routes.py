from gen_routes import *
head=['RouteLaw','RouteCheck','RouteBucket','RouteScan','RouteAct']
def segments(name,cap,cols):
 D=records(name)
 a=0;count=0
 ranges=[]
 for b in range(6561):
  q=len(D.get(b,[]))
  if count+q>cap or b-a>=cols:
   ranges.append((a,b,count));a=b;count=0
  count+=q
 ranges.append((a,6561,count))
 print(name,len(ranges),ranges[:7],sum(x[2]for x in ranges))
 mods=[];lemmas=[]
 for j,(a,b,z)in enumerate(ranges):
  tag=str(j).zfill(2)
  mods.append(segment(name,a,b,D,tag))
  lemmas.append(name+'Range'+tag)
 def join(xs):
  if len(xs)==1:return xs[0]
  return '(append '+join(xs[:len(xs)//2])+' '+join(xs[len(xs)//2:])+')'
 full=name.title()+'Complete'
 module(full,' '.join(mods),'theorem '+name+'_safe : Universal '+name+' :=\n  all_checked '+join(lemmas)+'\n')
 return mods+[full],lemmas+[name+'_safe']
p,h=segments('path',120,540)
q,g=segments('matching',120,540)
module('RouteBoth','PathComplete MatchingComplete','''theorem eight_inputs : Universal path ∧ Universal matching :=
  ⟨path_safe,matching_safe⟩
''')
tags=['twist_avg','apply_list','fetch_safe','checkAt_sound','checkRows_sound','trial_sound','buckets_verified','grid_covers','labels_all','scan_sound',ns+'.segment','all_checked']+h+g+['eight_inputs']
(folder/'CheckRoutes.lean').write_text('import RouteBoth\nopen OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile\n'+''.join('#print axioms '+t+'\n' for t in tags)+'#check eight_inputs\n')
(folder/'route-modules').write_text(' '.join([*head,*p,*q,'RouteBoth','CheckRoutes'])+'\n')
print('axioms',len(tags))
