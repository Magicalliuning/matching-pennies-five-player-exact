import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def matchingTape02 : Tape := fun n => (if n < 61 then (if n < 57 then (if n < 55 then 503065659684085313376548590663461663328371321593514873005295908130991284569627168747211426509449425428613283736087518589851637673676387410976060783443231414765678309317229312061474272813111786511963132297709917980249642494037739967660157809954383073590819753853965056336642268436565004231 else 30972907189999051935839) else (if n < 58 then 39384548182374321950679 else (if n < 60 then 4167 else 35989971210732261279039))) else (if n < 66 then (if n < 63 then 86967615 else (if n < 64 then 30825358007138601341015 else 3638)) else (if n < 69 then 4199 else (if n < 70 then 85919039 else 1343))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem matchingRange02 : Checked matching 54 81 :=
  segment (t:=matchingTape02) (act:=matchingAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
