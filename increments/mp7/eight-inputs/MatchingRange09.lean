import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def matchingTape09 : Tape := fun n => (if n < 749 then (if n < 740 then (if n < 735 then (if n < 732 then 77218893175289461474954 else (if n < 734 then 24682115688969402976154 else 87688490)) else (if n < 737 then 74710061674345075443794 else (if n < 738 then 4162 else 24534534980945926293394))) else (if n < 744 then (if n < 741 then 87164178 else (if n < 743 then 1282 else 1282)) else (if n < 746 then 96602594 else (if n < 747 then 1474 else 74858011677537910523994)))) else (if n < 763 then (if n < 753 then (if n < 750 then 4202 else (if n < 752 then 97126890 else 1482)) else (if n < 757 then 3938 else (if n < 760 then 70135451538870720138426 else 3178))) else (if n < 781 then (if n < 775 then 282725002 else (if n < 778 then 249171214 else 3178)) else (if n < 783 then 4314 else (if n < 786 then 616080433221013644452126875270205098135476297412422661391887502252796173467003058303271087446114155733626434694750571119900489551384768638054765223178861472483000576573248204095137062825045145688586823946964155943803764239231534744943089821676884871229366053988518543970524048476915503146 else 47998863251969043727898)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem matchingRange09 : Checked matching 731 789 :=
  segment (t:=matchingTape09) (act:=matchingAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
