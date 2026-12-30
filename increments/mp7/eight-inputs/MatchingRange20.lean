import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def matchingTape20 : Tape := fun n => (if n < 2272 then (if n < 2250 then (if n < 2247 then (if n < 2242 then 319862780438706502366851725816382723173321228246166354219154031231081897899985841553392128532652229509887239013499770548600907975232775809987827962795941473999615154789242870297506475280940569798087805548999531603949429054783406327236909771927238839854830781188206311301008889549738215520 else 26711288501927649217016) else (if n < 2248 then 47205623133226136438191 else 157223256)) else (if n < 2256 then (if n < 2251 then 26564032048129540884976 else 1280) else (if n < 2257 then 145688736 else (if n < 2271 then 1280 else 70098557487764757548216)))) else (if n < 2291 then (if n < 2289 then (if n < 2273 then 3176 else 282593928) else (if n < 2290 then 249040140 else 3176)) else (if n < 2309 then (if n < 2307 then 4312 else 3156) else (if n < 2325 then 3156 else (if n < 2326 then 77845704739023982693980 else 3176)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem matchingRange20 : Checked matching 2241 2349 :=
  segment (t:=matchingTape20) (act:=matchingAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
