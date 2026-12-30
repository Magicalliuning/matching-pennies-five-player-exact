import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def pathTape05 : Tape := fun n => (if n < 2939 then (if n < 2925 then (if n < 2921 then (if n < 2918 then (if n < 2917 then 45391795344056138462702422040187755870091636017945280161427890714121291673536551728446674790314181229255050297619776240 else 736) else (if n < 2919 then 324264060917907696 else 15163274860153186681542)) else (if n < 2923 then (if n < 2922 then 53870774 else 12890011080978711329009797062769159978290906258) else (if n < 2924 then 1186 else 37881074))) else (if n < 2934 then (if n < 2931 then (if n < 2927 then 15126380809047224091332 else 53739700) else (if n < 2933 then 53740244 else 820)) else (if n < 2936 then (if n < 2935 then 12845659354090132829720361355888219830595093648 else 1184) else (if n < 2937 then 37750000 else 53871318)))) else (if n < 2961 then (if n < 2949 then (if n < 2945 then (if n < 2943 then 822 else 15089486756635611366082) else (if n < 2947 then 53608626 else 130)) else (if n < 2954 then (if n < 2952 then 9481708083631428337922 else 98) else (if n < 2958 then 98 else 98))) else (if n < 2971 then (if n < 2965 then (if n < 2963 then 32637138 else 498) else (if n < 2970 then 130 else 12979215422923071010493828890504300285891314838)) else (if n < 2973 then (if n < 2972 then 1190 else 38143222) else (if n < 2976 then 9555496185018732380422 else 10957546689355671798386)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem pathRange05 : Checked path 2700 2979 :=
  segment (t:=pathTape05) (act:=pathAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
