import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def pathTape14 : Tape := fun n => (if n < 6201 then (if n < 6137 then (if n < 6089 then (if n < 6087 then (if n < 6082 then 16362327018459414070359 else 58917939) else (if n < 6088 then 94859888988194017 else 1249)) else (if n < 6094 then (if n < 6093 then 337 else 16325432967353451480149) else (if n < 6129 then 58786865 else (if n < 6130 then 16288538913842343904339 else 58917939)))) else (if n < 6183 then (if n < 6147 then (if n < 6141 then 131 else 22086291) else (if n < 6148 then 99 else 99)) else (if n < 6185 then (if n < 6184 then 95985806075167973 else 1253) else (if n < 6189 then 341 else (if n < 6195 then 22348439 else 33))))) else (if n < 6320 then (if n < 6244 then (if n < 6238 then (if n < 6237 then 22348437 else 16251644862736381314129) else (if n < 6243 then 58786865 else 97)) else (if n < 6257 then (if n < 6249 then 97 else 22086289) else (if n < 6318 then 129 else (if n < 6319 then 3191774736077446093873866108600894975057364618522927537725270691210116577064814957440843631331821778098011881985999281 else 108370825311355313)))) else (if n < 6327 then (if n < 6322 then (if n < 6321 then 65 else 2609416200208186609499602809046777211571863985) else (if n < 6323 then 45154737 else 65)) else (if n < 6329 then (if n < 6328 then 2653915604804746292577385877429560740725064113 else 45285809) else (if n < 6342 then 65 else (if n < 6343 then 21 else 21))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem pathRange14 : Checked path 6081 6345 :=
  segment (t:=pathTape14) (act:=pathAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
