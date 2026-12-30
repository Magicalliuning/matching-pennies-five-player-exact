import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def matchingTape17 : Tape := fun n => (if n < 1734 then (if n < 1710 then (if n < 1701 then (if n < 1694 then (if n < 1650 then 473919574580066840839072850836352967615803776341950316157487907756104010096029257504697836056675392550731089169883549293970037929462810221082073997376617181632811211706085562112384777807010414769922762917125899636094127293260692260705969390516104806017786540557077699645603537841971990435 else 39310760078375637616158) else (if n < 1697 then 3159 else 3159)) else (if n < 1704 then (if n < 1702 then 30751569904926676160595 else 3634) else (if n < 1707 then 4195 else (if n < 1708 then 85656891 else 1339)))) else (if n < 1720 then (if n < 1716 then (if n < 1714 then 4171 else 3360) else (if n < 1719 then 1483 else 86181171)) else (if n < 1725 then (if n < 1722 then 1331 else 1475) else (if n < 1728 then 1283 else (if n < 1731 then 24608323083157851473814 else 1286))))) else (if n < 1783 then (if n < 1757 then (if n < 1749 then (if n < 1746 then 234227798 else 86181158) else (if n < 1752 then 1286 else 1283)) else (if n < 1763 then (if n < 1760 then 218828507 else 4315) else (if n < 1766 then 3179 else (if n < 1782 then 3803 else 26637820150341466065396)))) else (if n < 1806 then (if n < 1789 then (if n < 1788 then 1284 else 145426596) else (if n < 1800 then 1284 else (if n < 1801 then 156436820 else 1284))) else (if n < 1824 then (if n < 1818 then 1283 else 3172) else (if n < 1838 then 3172 else (if n < 1844 then 185536639 else 3179))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem matchingRange17 : Checked matching 1647 1863 :=
  segment (t:=matchingTape17) (act:=matchingAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
