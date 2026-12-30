import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def pathTape08 : Tape := fun n => (if n < 3483 then (if n < 3429 then (if n < 3426 then (if n < 3413 then 20439056614311409746804 else 70255488) else (if n < 3427 then 351283597066371408 else (if n < 3428 then 336 else 1248))) else (if n < 3438 then (if n < 3431 then 20402162560800302170994 else (if n < 3433 then 70386562 else 130)) else (if n < 3440 then 98 else (if n < 3453 then 98 else 43123024)))) else (if n < 3618 then (if n < 3488 then (if n < 3485 then 20365268509694339580784 else (if n < 3486 then 70255488 else 96)) else (if n < 3493 then 96 else (if n < 3507 then 128 else 42991952))) else (if n < 3621 then (if n < 3619 then 352409514153345364 else (if n < 3620 then 340 else 1252)) else (if n < 3627 then 43385172 else (if n < 3642 then 43254100 else 32)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem pathRange08 : Checked path 3411 3951 :=
  segment (t:=pathTape08) (act:=pathAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
