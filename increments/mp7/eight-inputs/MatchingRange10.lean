import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def matchingTape10 : Tape := fun n => (if n < 816 then (if n < 798 then (if n < 792 then 28906484537509823842863 else (if n < 795 then 24534534980945926293394 else 1282)) else (if n < 810 then 233965650 else (if n < 812 then 595110034553181285879796892118601207569733768403420175781995444004925671703493914142468803505636263231008170447989213227772287260937986845656003342096395605416717259036564699496102625853945021271491207862672018394540675234124332617718485864182460851069930395824905326348307787824740043890 else 55968221484008540342602))) else (if n < 830 then (if n < 818 then 56005115534693602298188 else (if n < 828 then 1850 else 55857556781718303934788)) else (if n < 847 then (if n < 834 then 3122 else 3938) else (if n < 853 then 3158 else 3158))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem matchingRange10 : Checked matching 789 864 :=
  segment (t:=matchingTape10) (act:=matchingAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
