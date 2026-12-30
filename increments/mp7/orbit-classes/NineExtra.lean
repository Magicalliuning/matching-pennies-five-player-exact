import OrbitStore

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks

set_option exponentiation.threshold 1100
set_option maxRecDepth 15000
set_option maxHeartbeats 15000000

def nineExtra : List Tuple := [
  ⟨(232,232),(232,232),(59520,59520),(60032,60032),(60096,60096)⟩,
  ⟨(232,232),(232,232),(59520,59520),(60032,60032),(60104,60104)⟩,
  ⟨(232,232),(232,232),(59520,59520),(60032,60032),(61152,61152)⟩,
  ⟨(232,232),(232,232),(59520,59520),(60032,60032),(61160,61160)⟩,
  ⟨(232,232),(232,232),(59552,59552),(60032,60032),(59552,59552)⟩,
  ⟨(232,232),(232,232),(59616,59616),(61056,61056),(59616,59616)⟩,
  ⟨(128,128),(232,232),(43136,43136),(43136,43136),(43136,43136)⟩,
  ⟨(254,254),(128,128),(51336,60074),(51336,60074),(51336,60074)⟩]

def nineExtraStore : Store nine nineExtra :=
  packExtra (z:=0xeaaac888eaaac888eaaac8880080008000fe00fea880a880a880a880a880a88000e800e800800080e8e0e8e0ee80ee80e8e0e8e000e800e800e800e8e8a0e8a0ea80ea80e8a0e8a000e800e800e800e8eee8eee8ea80ea80e880e88000e800e800e800e8eee0eee0ea80ea80e880e88000e800e800e800e8eac8eac8ea80ea80e880e88000e800e800e800e8eac0eac0ea80ea80e880e88000e800e800e800e8) (len:=8) (by decide) (by decide) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
