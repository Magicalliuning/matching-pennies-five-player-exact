import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def matchingTape01 : Tape := fun n => (if n < 35 then (if n < 30 then (if n < 29 then 600466245103980361786210839206119109164588394857602234631308789406224505966306687646520505705461725031660899351018614880697965613572942327467011870433890934148616949471400308241647396398164343906515524797565060330531846310244554043486383612947732190120143208386962885118970223583584193846 else 77292681277604464297614) else (if n < 32 then 24755903788363872602014 else (if n < 33 then 87950638 else 74783849778343679756374))) else (if n < 48 then (if n < 45 then 4166 else (if n < 47 then 77145132094744013702790 else 3639)) else (if n < 50 then 87950622 else (if n < 51 then 1342 else 4198))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem matchingRange01 : Checked matching 27 54 :=
  segment (t:=matchingTape01) (act:=matchingAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
