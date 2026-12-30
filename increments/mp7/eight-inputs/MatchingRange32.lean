import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def matchingTape32 : Tape := fun n => (if n < 4620 then (if n < 4553 then (if n < 4543 then (if n < 4510 then 473622166707581375814153620549726377551941696971373784908137075511891567649032659874875990943813724899230030231537486362512502898743068445479558003574029765509781492910756143175820907051590805944683766697852814852638717078014588292315870799370954664679890403164470936485061635039760027553 else (if n < 4542 then 39273866027269675025948 else 60081975737219742764761)) else (if n < 4551 then (if n < 4544 then 176754905 else 3177) else (if n < 4552 then 218959577 else 4313))) else (if n < 4615 then (if n < 4571 then (if n < 4569 then 3177 else 67829122988478967910525) else (if n < 4614 then 3177 else 3157)) else (if n < 4618 then (if n < 4617 then 3157 else 30714673602055259623505) else (if n < 4619 then 4193 else 85525817)))) else (if n < 4638 then (if n < 4630 then (if n < 4626 then (if n < 4622 then 3632 else 1337) else (if n < 4628 then 4169 else 1481)) else (if n < 4636 then (if n < 4635 then 3360 else 86050097) else (if n < 4637 then 1473 else 1281))) else (if n < 4649 then (if n < 4646 then (if n < 4644 then 1329 else 26674389947222060304886) else (if n < 4647 then 145295526 else 1286)) else (if n < 4664 then (if n < 4662 then 1286 else 156305750) else (if n < 4665 then 1281 else 1286)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem matchingRange32 : Checked matching 4509 4671 :=
  segment (t:=matchingTape32) (act:=matchingAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
