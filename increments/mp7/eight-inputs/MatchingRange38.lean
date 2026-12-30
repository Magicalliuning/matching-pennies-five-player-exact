import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def matchingTape38 : Tape := fun n => (if n < 6374 then (if n < 6336 then (if n < 6322 then (if n < 6319 then 59934409102927918599889 else (if n < 6321 then 218304209 else 218173137)) else (if n < 6328 then (if n < 6327 then 3793 else 176230609) else (if n < 6330 then 4305 else 4305))) else (if n < 6345 then (if n < 6337 then 3169 else (if n < 6339 then 3169 else 3169)) else (if n < 6363 then (if n < 6348 then 67645355289130823782515 else 184750195) else (if n < 6366 then 3169 else 3169)))) else (if n < 6435 then (if n < 6399 then (if n < 6377 then 3155 else (if n < 6383 then 3155 else 3155)) else (if n < 6417 then (if n < 6400 then 67608109962614045479025 else 184619121) else (if n < 6418 then 3169 else 3169))) else (if n < 6487 then (if n < 6455 then 205589572 else (if n < 6486 then 3155 else 3153)) else (if n < 6513 then (if n < 6495 then 3153 else 3153) else (if n < 6560 then 3153 else 49)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem matchingRange38 : Checked matching 6318 6561 :=
  segment (t:=matchingTape38) (act:=matchingAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
