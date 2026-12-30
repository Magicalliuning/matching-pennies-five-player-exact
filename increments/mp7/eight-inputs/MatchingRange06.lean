import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def matchingTape06 : Tape := fun n => (if n < 252 then (if n < 243 then (if n < 234 then (if n < 192 then (if n < 191 then 614590997461310888610710160641850231969810124453014991316938759805757089214668385983485407673268215261711435723113296617785460596636660020833126081034041361181704063508390426785455543395202476383456889334067699700810326919148018671477061401334815269518553744607048866041612776353812582438 else 35953077159626298688829) else (if n < 194 then 24755903788363872602014 else 86836526)) else (if n < 237 then (if n < 235 then 60008197205139843780309 else 218566357) else (if n < 238 then 218435285 else 3797))) else (if n < 248 then (if n < 245 then (if n < 244 then 27744655762423221849712 else 3634) else (if n < 246 then 114230976 else 3632)) else (if n < 250 then (if n < 249 then 1824 else 114099906) else (if n < 251 then 1826 else 1805)))) else (if n < 267 then (if n < 261 then (if n < 256 then (if n < 254 then 3680 else 1792) else (if n < 258 then 3360 else 1794)) else (if n < 263 then (if n < 262 then 118818576 else 1834) else (if n < 264 then 1839 else 1832))) else (if n < 275 then (if n < 272 then (if n < 270 then 1837 else 24608323083157851473814) else (if n < 273 then 87426326 else 1286)) else (if n < 278 then (if n < 276 then 1286 else 96864742) else (if n < 288 then 1478 else 87426342)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem matchingRange06 : Checked matching 189 290 :=
  segment (t:=matchingTape06) (act:=matchingAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
