import PetalGrid1
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal

def band2 : Band := ⟨600000,660000,220000⟩
def cert2 : Tree :=
  (.fork .prob
    (.fork .mass
      (.fork .prob
        (.witness ⟨718800,0,0,466703⟩)
        (.witness ⟨494471,0,0,634381⟩))
      (.fork .mass
        (.fork .arm
          (.witness ⟨474174,0,1000000,818337⟩)
          (.fork .mass
            (.witness ⟨641086,0,0,716303⟩)
            (.witness ⟨708146,0,0,833930⟩)))
        (.fork .arm
          (.witness ⟨213775,606946,0,1047933⟩)
          (.fork .gap
            (.fork .gap
              (.witness ⟨467697,102017,1000000,1248405⟩)
              (.witness ⟨634964,7215,1000000,1181114⟩))
            (.witness ⟨5000000,1890733,0,1008679⟩)))))
    (.fork .mass
      (.witness ⟨0,0,0,634381⟩)
      (.fork .mass
        (.fork .prob
          (.fork .arm
            (.fork .gap
              (.witness ⟨51963,355228,1000000,898212⟩)
              (.fork .prob
                (.witness ⟨256148,156745,1000000,859354⟩)
                (.witness ⟨0,434338,1000000,848560⟩)))
            (.fork .prob
              (.fork .gap
                (.fork .mass
                  (.witness ⟨392377,0,0,796406⟩)
                  (.fork .prob
                    (.fork .arm
                      (.witness ⟨423234,24401,1000000,907631⟩)
                      (.witness ⟨517931,0,1000000,836180⟩))
                    (.fork .arm
                      (.witness ⟨377169,83165,1000000,893003⟩)
                      (.witness ⟨482594,0,1000000,868249⟩))))
                (.fork .mass
                  (.fork .arm
                    (.witness ⟨441073,0,899952,786070⟩)
                    (.witness ⟨548485,0,90405,786070⟩))
                  (.fork .prob
                    (.fork .arm
                      (.witness ⟨464250,0,1000000,875563⟩)
                      (.witness ⟨574227,0,1000000,813676⟩))
                    (.fork .arm
                      (.witness ⟨398791,60960,1000000,873312⟩)
                      (.witness ⟨495151,0,1000000,838431⟩)))))
              (.witness ⟨0,434338,1000000,848560⟩)))
          (.witness ⟨0,434338,1000000,848560⟩))
        (.fork .gap
          (.fork .arm
            (.witness ⟨37434,675063,1000000,997464⟩)
            (.fork .mass
              (.fork .prob
                (.fork .arm
                  (.fork .mass
                    (.fork .prob
                      (.fork .prob
                        (.witness ⟨378128,197212,1000000,975246⟩)
                        (.witness ⟨0,732486,1000000,946312⟩))
                      (.witness ⟨0,732486,1000000,946312⟩))
                    (.witness ⟨284895,320503,1000000,1040074⟩))
                  (.witness ⟨390432,193780,1000000,986160⟩))
                (.witness ⟨0,732518,1000000,951621⟩))
              (.fork .gap
                (.fork .prob
                  (.witness ⟨244815,374611,1000000,1254608⟩)
                  (.witness ⟨0,609063,1000000,1230215⟩))
                (.fork .prob
                  (.witness ⟨246754,436029,1000000,1168469⟩)
                  (.witness ⟨0,718450,1000000,1109009⟩)))))
          (.witness ⟨156782,5000000,1000000,963818⟩)))))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 4000000 in
theorem checked2 : verify band2 root cert2=true := by decide +kernel

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
