import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def matchingTape13 : Tape := fun n => (if n < 1377 then (if n < 1298 then (if n < 1278 then (if n < 1272 then 35842390505526240150839 else (if n < 1275 then 139922935 else 1287)) else (if n < 1284 then (if n < 1281 then 86443298 else 1282) else (if n < 1296 then 1287 else 55820636272385437337922))) else (if n < 1322 then (if n < 1302 then 3940 else (if n < 1314 then 3124 else 1842)) else (if n < 1350 then (if n < 1333 then 3361 else 3158) else (if n < 1356 then 28759481703179804739676 else 1287)))) else (if n < 1405 then (if n < 1382 then (if n < 1379 then 47021472633269792343461 else (if n < 1380 then 1285 else 145033386)) else (if n < 1388 then (if n < 1386 then 1285 else 156567890) else (if n < 1389 then 1285 else 1282))) else (if n < 1458 then (if n < 1449 then (if n < 1408 then 276695822 else 3178) else (if n < 1452 then 3173 else 3173)) else (if n < 1461 then (if n < 1459 then 502470843791897568213935509502155638036991687901304302166109561290653214247472488135510360160627104504971500529055314488178068969030078990694592114232375414245336846183278454886873030717450399076076515756396095315722522167832884340119519214551043174554614186628214086474940298779791921091 else 30899119087684049113179) else (if n < 1462 then 39310760078375717638099 else 4163)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem matchingRange13 : Checked matching 1269 1464 :=
  segment (t:=matchingTape13) (act:=matchingAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
