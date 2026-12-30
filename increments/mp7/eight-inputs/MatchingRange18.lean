import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def matchingTape18 : Tape := fun n => (if n < 2194 then (if n < 1893 then (if n < 1872 then (if n < 1864 then 43738019185584952773587 else (if n < 1866 then 3941 else 3125)) else (if n < 1876 then 1843 else (if n < 1890 then 3360 else 39495487035549445588502))) else (if n < 2188 then (if n < 1937 then 1286 else (if n < 2187 then 3159 else 599574021371229891728055318542484160877571407092468213343992391312011980517828433325441142111910303455178063887336533611212743080558670171201564616931674429408577293362193198288277916751282282101632097894447100401510220530280757921253562951843348095617228740740215779996591257097249754416)) else (if n < 2189 then 24645221637863440385944 else (if n < 2193 then 74673167623239112853584 else 77181999124183498884744)))) else (if n < 2203 then (if n < 2197 then (if n < 2195 then 87557416 else (if n < 2196 then 4160 else 24497825574607187347344)) else (if n < 2198 then 1280 else (if n < 2202 then 96471520 else 87033104))) else (if n < 2206 then (if n < 2204 then 1280 else (if n < 2205 then 1472 else 74821000534628342696024)) else (if n < 2211 then (if n < 2207 then 96995816 else 3936) else (if n < 2212 then 4200 else 1480)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem matchingRange18 : Checked matching 1863 2214 :=
  segment (t:=matchingTape18) (act:=matchingAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
