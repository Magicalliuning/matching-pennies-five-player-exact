import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def pathTape07 : Tape := fun n => (if n < 3269 then (if n < 3213 then (if n < 3173 then (if n < 3167 then (if n < 3166 then 9634060083978528968652747223668879812569596020 else 64) else (if n < 3171 then 28312240 else 20)) else (if n < 3178 then (if n < 3177 then 20 else 9634156722706509019784514228719889443112222838) else (if n < 3179 then 64 else 28312242))) else (if n < 3225 then (if n < 3215 then (if n < 3214 then 9634058722849060967986242981071706453268496496 else 64) else (if n < 3219 then 28312240 else 7969187096361696232096)) else (if n < 3232 then (if n < 3231 then 20 else 121598916542333074) else (if n < 3233 then 64 else (if n < 3267 then 432 else 16))))) else (if n < 3328 then (if n < 3321 then (if n < 3280 then (if n < 3273 then 16 else 16) else (if n < 3285 then 0 else 16)) else (if n < 3323 then (if n < 3322 then 9634156722706509019784514154931787162468745330 else 64) else (if n < 3327 then 28312242 else 121598933721940112))) else (if n < 3402 then (if n < 3333 then (if n < 3329 then 64 else 432) else (if n < 3339 then 20 else 7969187659320239719074)) else (if n < 3404 then (if n < 3403 then 38457013394746239147749239244428912538581092919736707721505941795651458157653032573812048564589705736987205217148732240 else 832) else (if n < 3405 then 274724258855256256 else (if n < 3407 then 20475950665417372337014 else 70386562))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem pathRange07 : Checked path 3165 3411 :=
  segment (t:=pathTape07) (act:=pathAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
