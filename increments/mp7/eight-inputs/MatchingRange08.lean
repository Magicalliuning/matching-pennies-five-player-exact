import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def matchingTape08 : Tape := fun n => (if n < 628 then (if n < 585 then (if n < 567 then (if n < 552 then (if n < 550 then 86443319 else 1335) else (if n < 555 then 1479 else 1287)) else (if n < 569 then (if n < 568 then 74894788636840267876444 else 97257964) else (if n < 573 then 3940 else (if n < 574 then 4204 else 1484)))) else (if n < 605 then (if n < 593 then (if n < 586 then 4172 else 1484) else (if n < 603 then 3361 else 282331780)) else (if n < 621 then (if n < 609 then 4308 else 4308) else (if n < 622 then 28758885820654034553383 else (if n < 627 then 234621020 else 1287))))) else (if n < 659 then (if n < 651 then (if n < 649 then (if n < 648 then 1287 else 35805681099187501204789) else (if n < 650 then 166004165 else 1285)) else (if n < 653 then (if n < 652 then 85263669 else 1477) else (if n < 657 then 1285 else (if n < 658 then 86312245 else 1477)))) else (if n < 680 then (if n < 675 then (if n < 660 then 1285 else 1333) else (if n < 677 then 28722356555551611357733 else (if n < 678 then 1285 else 234752094))) else (if n < 721 then (if n < 720 then 1285 else 3173) else (if n < 723 then 3173 else (if n < 729 then 3173 else 599871429307075099756479315490252985185807791405210963670435024501845756060041177253099638006919638237919328233375627579928464251456031982328874911076739865629190208281562011037699633155869510921597593049795395477580366432845747822732963395087905877936392709959387225661831129478538071346))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem matchingRange08 : Checked matching 549 731 :=
  segment (t:=matchingTape08) (act:=matchingAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
