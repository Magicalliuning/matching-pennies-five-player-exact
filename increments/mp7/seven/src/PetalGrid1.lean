import PetalMatrix
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal

def band1 : Band := ⟨0,600000,0⟩
def cert1 : Tree :=
  (.fork .prob
    (.fork .mass
      (.fork .prob
        (.witness ⟨820445,0,0,406284⟩)
        (.witness ⟨614185,0,0,539335⟩))
      (.fork .mass
        (.fork .arm
          (.witness ⟨385246,384093,0,686932⟩)
          (.witness ⟨789064,1342,0,688555⟩))
        (.fork .arm
          (.witness ⟨136271,849224,0,824686⟩)
          (.fork .arm
            (.fork .prob
              (.witness ⟨952923,0,0,880341⟩)
              (.witness ⟨410144,513088,0,880341⟩))
            (.fork .gap
              (.fork .gap
                (.witness ⟨552439,332030,0,949910⟩)
                (.witness ⟨603810,394166,0,869210⟩))
              (.witness ⟨5000000,174797,0,883124⟩))))))
    (.fork .mass
      (.witness ⟨0,0,0,539335⟩)
      (.fork .mass
        (.fork .arm
          (.witness ⟨183760,614557,0,665015⟩)
          (.fork .mass
            (.fork .prob
              (.fork .prob
                (.witness ⟨561873,159393,0,664634⟩)
                (.witness ⟨0,740149,0,655069⟩))
              (.witness ⟨0,740149,0,655069⟩))
            (.fork .gap
              (.witness ⟨394423,432085,0,703947⟩)
              (.witness ⟨422555,476850,0,680810⟩))))
        (.witness ⟨152251,842609,0,819121⟩))))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 4000000 in
theorem checked1 : verify band1 root cert1=true := by decide +kernel

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
