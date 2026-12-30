import NineKey000
import NineKey001
import NineKey002
import NineKey003
import NineKey004
import NineKey005
import NineKey006
import NineKey007
import NineKey008
import NineKey009
import NineKey010
import NineKey011
import NineKey012
import NineKey013
import NineKey014
import NineKey015
import NineKey016
import NineKey017
import NineKey018
import NineKey019
import NineKey020
import NineKey021
import NineKey022
import NineKey023
import NineKey024

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (Layout Idx nine ten)
set_option maxRecDepth 11000
set_option maxHeartbeats 10000000

theorem nine_cover : Covers nine nineAllowed 0 (limit nine) :=
  (merge (merge (merge (merge nineKey000 (merge nineKey001 nineKey002)) (merge nineKey003 (merge nineKey004 nineKey005))) (merge (merge nineKey006 (merge nineKey007 nineKey008)) (merge nineKey009 (merge nineKey010 nineKey011)))) (merge (merge (merge nineKey012 (merge nineKey013 nineKey014)) (merge nineKey015 (merge nineKey016 nineKey017))) (merge (merge nineKey018 (merge nineKey019 nineKey020)) (merge (merge nineKey021 nineKey022) (merge nineKey023 nineKey024)))))

theorem nine_reduced {p : Bias} {r : Axis} {u : Tab} {w : ℝ}
    (ht : Least p u (value 7) w) (hr : Isolated p r) (D : Frame p r nine) :
    ∃ k∈nineTags, ∃ R∈candidates nine k, ¬Bundles.Masks.Can nine R := by
  obtain ⟨U,c,h⟩ := chosen ht hr D nine_spec
  obtain ⟨k,hk,_,R,hR,hc⟩ := restricted nine_cover h
  exact ⟨k,List.contains_iff_mem.mp hk,R,complete hR,hc⟩

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
