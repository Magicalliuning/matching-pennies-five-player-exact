import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def matchingTape25 : Tape := fun n => (if n < 3716 then (if n < 3696 then (if n < 3678 then 594812626594277646600488786922059548438306564519973819896221726802780282028085995405489334422103592455272197123571066531566326615075298519229603937864111550485440698055884916627237119963858639469501569278194052496280069339557917936981270936918871392055682624426280146477593467611747716208 else (if n < 3690 then 28833010285463261808726 else 28685693600967879559256)) else (if n < 3707 then (if n < 3701 then 1283 else 67792228932012967923835) else (if n < 3710 then 3179 else 185274491))) else (if n < 3747 then (if n < 3729 then 3179 else (if n < 3730 then 77771916631452020117080 else 3176)) else (if n < 3765 then (if n < 3748 then 276302600 else 3176) else (if n < 3785 then 3156 else 206244936))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem matchingRange25 : Checked matching 3672 3807 :=
  segment (t:=matchingTape25) (act:=matchingAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
