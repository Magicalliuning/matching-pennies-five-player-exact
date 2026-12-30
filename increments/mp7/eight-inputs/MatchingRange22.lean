import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def matchingTape22 : Tape := fun n => (if n < 2702 then (if n < 2680 then (if n < 2673 then (if n < 2421 then (if n < 2378 then 594812626594277646600488786922059548438306564519973819896221726802780282028085995405489334422103592455272197123571066531566326615075298519229603937864111550485440698055884916627237119963858639469501569278194052496280069339557917936981270936918871392055682624426280146477593467611747716208 else 28869902088218216302672) else (if n < 2422 then 67681898064825970659445 else 184881269)) else (if n < 2675 then (if n < 2674 then 77034447689660671985280 else 87557400) else (if n < 2679 then 4192 else 3633))) else (if n < 2688 then (if n < 2683 then (if n < 2682 then 1336 else 87033120) else (if n < 2684 then 1280 else 1472)) else (if n < 2692 then (if n < 2691 then 1328 else 4168) else (if n < 2699 then 1480 else (if n < 2700 then 3361 else 55783770931306192439616))))) else (if n < 2736 then (if n < 2727 then (if n < 2718 then (if n < 2706 then 3126 else 3942) else (if n < 2726 then 1840 else 3361)) else (if n < 2733 then (if n < 2728 then 47058042430150386582951 else 145164456) else (if n < 2734 then 1287 else 1287))) else (if n < 2758 then (if n < 2742 then (if n < 2737 then 156698960 else 1280) else (if n < 2757 then 1287 else 249040136)) else (if n < 2775 then (if n < 2759 then 3176 else 4312) else (if n < 2793 then 3800 else (if n < 2811 then 3156 else 276564748))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem matchingRange22 : Checked matching 2376 2812 :=
  segment (t:=matchingTape22) (act:=matchingAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
