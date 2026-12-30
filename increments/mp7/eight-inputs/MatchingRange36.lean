import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def matchingTape36 : Tape := fun n => (if n < 5280 then (if n < 5271 then 473622166707581375814153620549726377408747177378998978886043155843516476144105078390093035513908665149695884057219601414732093141653288431127634814439235284425957475479249745014497112450400941762223466616380530073159917491666698059742997753159755764293328892048863826503678595493760470130 else (if n < 5273 then 67755334880907005333625 else 3177)) else (if n < 5299 then (if n < 5282 then 185143417 else 3177) else (if n < 5343 then 206113866 else 3157)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem matchingRange36 : Checked matching 5238 5778 :=
  segment (t:=matchingTape36) (act:=matchingAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
