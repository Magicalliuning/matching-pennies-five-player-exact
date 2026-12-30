import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def matchingTape03 : Tape := fun n => (if n < 100 then (if n < 87 then (if n < 82 then 600168837227132356755144671102135368538144162889843634758621903572126055469895365178055783473775996914411561179784560668008907205340454728073955947089952580429177088078724453903864920009802777816132302276593825293264997913274724475478061637689434592711202114407694902886975386061517360436 else (if n < 83 then 24719009737257910011804 else 74746955727237717166164)) else (if n < 89 then (if n < 88 then 77255787226498501707404 else 87819564) else (if n < 99 then 4164 else 77108235791872597165700))) else (if n < 117 then (if n < 105 then (if n < 101 then 87819548 else 4196) else (if n < 106 then 3637 else 1340)) else (if n < 123 then (if n < 119 then 70024778955684858563764 else 248777990) else (if n < 125 then 248777988 else 3796))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem matchingRange03 : Checked matching 81 135 :=
  segment (t:=matchingTape03) (act:=matchingAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
