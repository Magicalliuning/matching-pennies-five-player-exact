import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def matchingTape28 : Tape := fun n => (if n < 4385 then (if n < 4378 then (if n < 4376 then (if n < 4375 then 502173435918096833651711634888240800657489267653183152836778372751328203314206359185513140228956867006379187187996114610715799756162857361916639097877892457608602853284722221144891827634386927878121175947259374420185748553682954204517332259124110405512382031950016029470651091172502605761 else 39273866027269755047889) else (if n < 4377 then 35879289060231829062969 else 30862225036578086522969)) else (if n < 4383 then (if n < 4379 then 4161 else 86574393) else (if n < 4384 then 39421698938658984890329 else 3937))) else (if n < 4393 then (if n < 4388 then (if n < 4386 then 166266313 else 4201) else (if n < 4392 then 1481 else 35731892996975576024369)) else (if n < 4395 then (if n < 4394 then 165742017 else 1281) else (if n < 4396 then 85001521 else (if n < 4397 then 1473 else 1281)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem matchingRange28 : Checked matching 4374 4401 :=
  segment (t:=matchingTape28) (act:=matchingAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
