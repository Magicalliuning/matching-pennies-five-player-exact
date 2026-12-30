from pathlib import Path
w=Path(__file__).parent
for k,title in [(9, 'Nine')]:
 p=title.lower()
 name='Check'+title+'List'
 s='import '+title+'Set\nopen OMA.S_matching_pennies_pairwise_shared_dice\n'
 items=(w/f'part{k}-modules').read_text().strip().split()
 tags=['shared','cap_good','many','not_here']+[i[0].lower()+i[1:]+'_ok' for i in items]+[p+'Set_count']
 s+=''.join('#print axioms Bundles.Masks.'+q+'\n'for q in tags)
 s+='#check Bundles.Masks.'+p+'Set_ok\n#check Bundles.Masks.'+p+'Set_count\n'
 s+='''example {R : Bundles.Profile.Rows} (h : ¬ Bundles.Masks.Can '''+'Bundles.Masks.'+p+''' R) :
    Bundles.Masks.tuple R ∉ Bundles.Masks.'''+p+'''Set :=
  Bundles.Masks.not_here Bundles.Masks.'''+p+'''Set_ok h
'''
 (w/(name+'.lean')).write_text(s)
 (w/f'list{k}-modules').write_text(' '.join((['MaskShare','MaskBuckets']if k==9 else [])+items+[name])+'\n')
 print(title,len(tags),'queries')
