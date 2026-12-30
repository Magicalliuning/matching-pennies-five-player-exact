import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def pathTape15 : Tape := fun n => (if n < 6401 then (if n < 6355 then (if n < 6347 then (if n < 6346 then 2520213219393294929477559960693502054713459121 else 45154737) else (if n < 6348 then 65 else (if n < 6354 then 12414852699604969914801 else 41378561064632753))) else (if n < 6369 then (if n < 6356 then 433 else 65) else (if n < 6399 then 21 else (if n < 6400 then 2564711262777311288276132094692195433960374705 else 45285809)))) else (if n < 6423 then (if n < 6403 then (if n < 6402 then 65 else 40815593931604401) else (if n < 6404 then 433 else (if n < 6408 then 65 else 12451746750710932505009))) else (if n < 6537 then (if n < 6534 then 21 else (if n < 6535 then 17 else 17)) else (if n < 6543 then 17 else (if n < 6560 then 17 else 1)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem pathRange15 : Checked path 6345 6561 :=
  segment (t:=pathTape15) (act:=pathAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
