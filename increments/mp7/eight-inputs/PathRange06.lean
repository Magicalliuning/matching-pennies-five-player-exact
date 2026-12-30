import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def pathTape06 : Tape := fun n => (if n < 3072 then (if n < 3003 then (if n < 2990 then (if n < 2985 then (if n < 2981 then 32768212 else 500) else (if n < 2988 then 500 else (if n < 2989 then 90637356309414194 else 306))) else (if n < 2999 then (if n < 2991 then 322 else (if n < 2997 then 33947926 else 15052592705529648775872)) else (if n < 3000 then 53477552 else (if n < 3002 then 96 else 96)))) else (if n < 3051 then (if n < 3013 then (if n < 3005 then 32506064 else (if n < 3007 then 496 else 128)) else (if n < 3015 then 128 else (if n < 3018 then 9444814032525465747712 else 96))) else (if n < 3057 then (if n < 3053 then 53478096 else (if n < 3054 then 816 else 96)) else (if n < 3061 then 496 else (if n < 3069 then 128 else 33554704))))) else (if n < 3096 then (if n < 3083 then (if n < 3079 then (if n < 3078 then 96 else 12934863699523662758002177807852909512246953108) else (if n < 3080 then 1188 else (if n < 3081 then 38012148 else 32899286))) else (if n < 3086 then (if n < 3084 then 502 else (if n < 3085 then 90074423535599920 else 304)) else (if n < 3087 then 320 else (if n < 3093 then 9518602133912769790212 else 33816852)))) else (if n < 3114 then (if n < 3107 then (if n < 3099 then 10920652638249709208176 else (if n < 3105 then 502 else 53609170)) else (if n < 3109 then 818 else (if n < 3111 then 130 else 33685778))) else (if n < 3159 then (if n < 3120 then 98 else (if n < 3123 then 98 else 498)) else (if n < 3160 then 17022081527128934217000120759395117268493970257537328835636065542204996044013779350625324937398600408490732650958422096 else (if n < 3161 then 64 else 121600153511526784))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem pathRange06 : Checked path 2979 3165 :=
  segment (t:=pathTape06) (act:=pathAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
