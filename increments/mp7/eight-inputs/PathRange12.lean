import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def pathTape12 : Tape := fun n => (if n < 5853 then (if n < 5839 then (if n < 5835 then (if n < 5833 then 29670230734392963806206594800856183866506039908252970802952862544961353960204066283472119379056338694322945964836586625 else (if n < 5834 then 67840352839730305 else 737)) else (if n < 5837 then (if n < 5836 then 26114592882448940561223927836508303506434884163 else 83034691) else (if n < 5838 then 1187 else 13115686549450698195767))) else (if n < 5847 then (if n < 5842 then (if n < 5841 then 11993911 else 26069979818702554103914849257042721154908881473) else (if n < 5843 then 82903617 else 1185)) else (if n < 5850 then (if n < 5848 then 47645495 else 823) else (if n < 5851 then 13078792498344735605557 else 11862837)))) else (if n < 5869 then (if n < 5861 then (if n < 5859 then (if n < 5854 then 47514421 else 821) else (if n < 5860 then 26203797224393300242669274628320593100966134343 else 83296839)) else (if n < 5865 then (if n < 5862 then 1191 else 11566289525267358745171) else (if n < 5868 then 4851576727702068462087 else 86415244543590723))) else (if n < 5878 then (if n < 5874 then (if n < 5870 then 323 else 307) else (if n < 5877 then 18285063 else 13959669)) else (if n < 5886 then (if n < 5880 then 501 else 501) else (if n < 5887 then 13041898445933122880307 else 11731763)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem pathRange12 : Checked path 5571 5889 :=
  segment (t:=pathTape12) (act:=pathAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
