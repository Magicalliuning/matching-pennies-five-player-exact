import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def matchingTape33 : Tape := fun n => (if n < 4785 then (if n < 4700 then (if n < 4680 then (if n < 4672 then 43701153844505707875281 else (if n < 4674 then 3127 else 3943)) else (if n < 4698 then (if n < 4684 then 1841 else 3360) else (if n < 4699 then 24571613676819112527764 else 1284))) else (if n < 4734 then (if n < 4717 then (if n < 4716 then 234096724 else 86050084) else (if n < 4718 then 1284 else 1281)) else (if n < 4752 then (if n < 4736 then 3172 else 3172) else (if n < 4753 then 39532148310384426550804 else 1284)))) else (if n < 5103 then (if n < 4794 then (if n < 4786 then 218697433 else (if n < 4787 then 4313 else 3177)) else (if n < 4814 then (if n < 4812 then 3801 else 185405565) else (if n < 4857 then 3177 else 3157))) else (if n < 5112 then (if n < 5106 then (if n < 5105 then 613996181706506457441014711847219699262491177693322866260261961194877943558180361082544143803572809163385534185114646742217843839491024529894210705757813631708850231845814251203313717156989999466793147758477251431253111408060878803554042125842022623989308072528397029615141255656994115618 else 35879289060231829062969) else (if n < 5108 then 24682115688969402976154 else 86574378)) else (if n < 5115 then (if n < 5114 then 47851264529547061757458 else 140054009) else (if n < 5117 then 1282 else 1282)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem matchingRange33 : Checked matching 4671 5121 :=
  segment (t:=matchingTape33) (act:=matchingAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
