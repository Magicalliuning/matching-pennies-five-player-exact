import PetalGrid3
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal

def band4 : Band := ⟨720000,1000000,450000⟩
def cert4 : Tree :=
  (.fork .prob
    (.fork .mass
      (.witness ⟨375113,0,0,761003⟩)
      (.fork .mass
        (.witness ⟨472256,0,0,950194⟩)
        (.witness ⟨527999,0,0,1538705⟩)))
    (.fork .mass
      (.witness ⟨0,0,0,788802⟩)
      (.fork .mass
        (.fork .prob
          (.fork .arm
            (.fork .prob
              (.fork .gap
                (.witness ⟨128040,0,0,1197562⟩)
                (.witness ⟨203742,0,313764,1185116⟩))
              (.witness ⟨12161,0,1000000,1166447⟩))
            (.fork .gap
              (.witness ⟨231053,0,0,1197562⟩)
              (.fork .prob
                (.witness ⟨295783,0,14151,1185116⟩)
                (.witness ⟨187294,0,367982,1185116⟩))))
          (.witness ⟨0,0,1000000,1185116⟩))
        (.fork .prob
          (.fork .gap
            (.fork .arm
              (.fork .mass
                (.witness ⟨116110,0,1000000,1293124⟩)
                (.witness ⟨112547,0,1000000,1674127⟩))
              (.fork .mass
                (.fork .prob
                  (.witness ⟨251946,0,696281,1306634⟩)
                  (.witness ⟨89439,0,1000000,1334694⟩))
                (.witness ⟨178184,0,1000000,1634582⟩)))
            (.fork .arm
              (.fork .mass
                (.witness ⟨146453,0,1000000,1239083⟩)
                (.witness ⟨135906,0,1000000,1596450⟩))
              (.fork .prob
                (.witness ⟨259512,0,985259,1261680⟩)
                (.witness ⟨195905,0,1000000,1340129⟩))))
          (.fork .mass
            (.witness ⟨0,0,1000000,1418873⟩)
            (.witness ⟨10265,0,1000000,1733444⟩))))))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 4000000 in
theorem checked4 : verify band4 root cert4=true := by decide +kernel

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
