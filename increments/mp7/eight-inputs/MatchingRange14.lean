import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def matchingTape14 : Tape := fun n => (if n < 1483 then (if n < 1474 then (if n < 1468 then (if n < 1465 then 35916183111337791653179 else (if n < 1467 then 86705467 else 39458710081568552718299)) else (if n < 1470 then 4203 else (if n < 1473 then 3939 else 166397387))) else (if n < 1479 then (if n < 1476 then 1483 else (if n < 1477 then 35768602403314314970419 else 85132595)) else (if n < 1480 then 165873091 else (if n < 1482 then 1475 else 1283)))) else (if n < 1509 then (if n < 1491 then (if n < 1485 then 1283 else (if n < 1488 then 615485617292818645773415161211003867580960537620826868780250091268478299053679307971209642531075919408194298816966533147753093839394100998580108229920985070351333817532676298406571909574246573720332396201001082161195628595314025182484577606702916474300642630301458922167983104526706937902 else 48072651348614776227358)) else (if n < 1503 then 28832696440864091343403 else (if n < 1506 then 35768602403314314970419 else 139660787))) else (if n < 1520 then (if n < 1514 then 1283 else (if n < 1517 then 60118869788325705354971 else 176885979)) else (if n < 1526 then (if n < 1523 then 3179 else 219090651) else (if n < 1529 then 4315 else 3179)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem matchingRange14 : Checked matching 1464 1539 :=
  segment (t:=matchingTape14) (act:=matchingAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
