import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def matchingTape23 : Tape := fun n => (if n < 3179 then (if n < 2907 then (if n < 2844 then (if n < 2836 then (if n < 2835 then 3176 else 35805681099187501204789) else (if n < 2837 then 139791861 else 1285)) else (if n < 2846 then (if n < 2845 then 86312224 else 1280) else (if n < 2862 then 1285 else (if n < 2864 then 28722356564661310982238 else 1285)))) else (if n < 3167 then (if n < 3159 then (if n < 2908 then 3173 else 3173) else (if n < 3161 then 69950990853472933383344 else (if n < 3165 then 248515842 else 248515840))) else (if n < 3170 then (if n < 3168 then 3792 else 3168) else (if n < 3174 then 3168 else (if n < 3177 then 3168 else 282069632))))) else (if n < 3243 then (if n < 3205 then (if n < 3187 then (if n < 3183 then 4304 else 4304) else (if n < 3193 then 3154 else 3154)) else (if n < 3219 then (if n < 3213 then 3154 else 77661937039675838565970) else (if n < 3222 then 275909378 else (if n < 3228 then 3168 else 3168)))) else (if n < 3321 then (if n < 3261 then (if n < 3245 then 3152 else 3152) else (if n < 3280 then 3152 else (if n < 3297 then 48 else 3152))) else (if n < 3330 then (if n < 3323 then 77624691713159060262480 else 275778304) else (if n < 3332 then 3168 else (if n < 3349 then 3168 else 3154))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem matchingRange23 : Checked matching 2812 3352 :=
  segment (t:=matchingTape23) (act:=matchingAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
