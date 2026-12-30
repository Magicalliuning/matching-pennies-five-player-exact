import TenKey000
import TenKey001
import TenKey002
import TenKey003
import TenKey004
import TenKey005
import TenKey006
import TenKey007
import TenKey008
import TenKey009
import TenKey010
import TenKey011
import TenKey012
import TenKey013
import TenKey014
import TenKey015
import TenKey016
import TenKey017
import TenKey018
import TenKey019
import TenKey020
import TenKey021
import TenKey022
import TenKey023
import TenKey024
import TenKey025
import TenKey026
import TenKey027
import TenKey028
import TenKey029
import TenKey030
import TenKey031
import TenKey032
import TenKey033
import TenKey034
import TenKey035
import TenKey036
import TenKey037
import TenKey038
import TenKey039
import TenKey040
import TenKey041
import TenKey042
import TenKey043
import TenKey044
import TenKey045
import TenKey046
import TenKey047
import TenKey048
import TenKey049
import TenKey050
import TenKey051
import TenKey052
import TenKey053
import TenKey054
import TenKey055
import TenKey056
import TenKey057
import TenKey058
import TenKey059
import TenKey060
import TenKey061
import TenKey062
import TenKey063
import TenKey064
import TenKey065
import TenKey066
import TenKey067
import TenKey068
import TenKey069
import TenKey070
import TenKey071
import TenKey072

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (Layout Idx nine ten)
set_option maxRecDepth 11000
set_option maxHeartbeats 10000000

theorem ten_cover : Covers ten tenAllowed 0 (limit ten) :=
  (merge (merge (merge (merge (merge (merge tenKey000 tenKey001) (merge tenKey002 tenKey003)) (merge (merge tenKey004 tenKey005) (merge tenKey006 (merge tenKey007 tenKey008)))) (merge (merge (merge tenKey009 tenKey010) (merge tenKey011 tenKey012)) (merge (merge tenKey013 tenKey014) (merge tenKey015 (merge tenKey016 tenKey017))))) (merge (merge (merge (merge tenKey018 tenKey019) (merge tenKey020 tenKey021)) (merge (merge tenKey022 tenKey023) (merge tenKey024 (merge tenKey025 tenKey026)))) (merge (merge (merge tenKey027 tenKey028) (merge tenKey029 tenKey030)) (merge (merge tenKey031 tenKey032) (merge tenKey033 (merge tenKey034 tenKey035)))))) (merge (merge (merge (merge (merge tenKey036 tenKey037) (merge tenKey038 tenKey039)) (merge (merge tenKey040 tenKey041) (merge tenKey042 (merge tenKey043 tenKey044)))) (merge (merge (merge tenKey045 tenKey046) (merge tenKey047 tenKey048)) (merge (merge tenKey049 tenKey050) (merge tenKey051 (merge tenKey052 tenKey053))))) (merge (merge (merge (merge tenKey054 tenKey055) (merge tenKey056 tenKey057)) (merge (merge tenKey058 tenKey059) (merge tenKey060 (merge tenKey061 tenKey062)))) (merge (merge (merge tenKey063 tenKey064) (merge tenKey065 (merge tenKey066 tenKey067))) (merge (merge tenKey068 tenKey069) (merge tenKey070 (merge tenKey071 tenKey072)))))))

theorem ten_reduced {p : Bias} {r : Axis} {u : Tab} {w : ℝ}
    (ht : Least p u (value 7) w) (hr : Isolated p r) (D : Frame p r ten) :
    ∃ k∈tenTags, ∃ R∈candidates ten k, ¬Bundles.Masks.Can ten R := by
  obtain ⟨U,c,h⟩ := chosen ht hr D ten_spec
  obtain ⟨k,hk,_,R,hR,hc⟩ := restricted ten_cover h
  exact ⟨k,List.contains_iff_mem.mp hk,R,complete hR,hc⟩

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
