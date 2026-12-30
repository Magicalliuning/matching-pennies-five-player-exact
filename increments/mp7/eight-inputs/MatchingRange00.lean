import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def matchingTape00 : Tape := fun n => (if n < 12 then (if n < 6 then (if n < 3 then (if n < 1 then 552138220570256194309562191125312724963556138200986297339711128396201307611052349557549137119081273507672282039196431199432090469523522238146822207065907530044655790799186500286705348464981219794088675407482445611048024452241385047146755583481937344227940051196230406741555696520091668096 else (if n < 2 then 27929143469418766536314 else 68382853504543084971499)) else (if n < 4 then 27892249418312803946104 else (if n < 5 then 3688 else 119211800))) else (if n < 9 then (if n < 7 then 68345959453437122381289 else (if n < 8 then 119080730 else 3689)) else (if n < 10 then 27818443864635147030132 else (if n < 11 then 3638 else 113968836)))) else (if n < 19 then (if n < 16 then (if n < 14 then 3636 else (if n < 15 then 1828 else 113837766)) else (if n < 17 then 1830 else (if n < 18 then 1801 else 68272153899759465465317))) else (if n < 22 then (if n < 20 then 113575626 else (if n < 21 then 3639 else 113706696)) else (if n < 24 then (if n < 23 then 1800 else 1831) else (if n < 25 then 3637 else 1829)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem matchingRange00 : Checked matching 0 27 :=
  segment (t:=matchingTape00) (act:=matchingAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
