import EqualGrid
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Equal
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool}
  {x s h q y l m n d j z a v w : ℝ}
open FourDim

def boxR00 : Region := ⟨⟨0,1,4⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩
def treeR00 : Channel.Grid Route :=
  (.leaf .short)
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR00 : FourDim.run testAt boxR00 treeR00=true := by decide +kernel

def boxR010 : Region := ⟨⟨1,2,4⟩,⟨0,1,2⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩
def treeR010 : Channel.Grid Route :=
  (.split .arm
    (.leaf .sm)
    (.split .mass
      (.split .prob
        (.leaf .k)
        (.split .gap
          (.split .mass
            (.leaf .bad)
            (.leaf .sqr))
          (.split .mass
            (.split .arm
              (.leaf .k)
              (.split .mass
                (.leaf .ex)
                (.leaf .j)))
            (.split .mass
              (.leaf .j)
              (.leaf .low)))))
      (.split .gap
        (.leaf .sqr)
        (.leaf .lowc))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR010 : FourDim.run testAt boxR010 treeR010=true := by decide +kernel

def boxR01100 : Region := ⟨⟨1,2,4⟩,⟨1,2,2⟩,⟨0,1,2⟩,⟨0,1,2⟩⟩
def treeR01100 : Channel.Grid Route :=
  (.split .arm
    (.split .mass
      (.split .gap
        (.leaf .bad)
        (.split .mass
          (.leaf .ex)
          (.split .prob
            (.leaf .j)
            (.split .prob
              (.leaf .k)
              (.leaf .bad)))))
      (.leaf .j))
    (.split .mass
      (.split .prob
        (.split .mass
          (.leaf .ex)
          (.split .mass
            (.leaf .ex)
            (.leaf .j)))
        (.leaf .ex))
      (.split .prob
        (.leaf .j)
        (.split .mass
          (.split .prob
            (.leaf .k)
            (.split .arm
              (.split .mass
                (.leaf .ex)
                (.leaf .k))
              (.leaf .ex)))
          (.leaf .k)))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR01100 : FourDim.run testAt boxR01100 treeR01100=true := by decide +kernel

def boxR01101 : Region := ⟨⟨1,2,4⟩,⟨1,2,2⟩,⟨0,1,2⟩,⟨1,2,2⟩⟩
def treeR01101 : Channel.Grid Route :=
  (.split .arm
    (.split .mass
      (.split .mass
        (.leaf .ex)
        (.split .prob
          (.leaf .j)
          (.split .mass
            (.leaf .ex)
            (.leaf .k))))
      (.leaf .j))
    (.split .mass
      (.split .prob
        (.split .mass
          (.leaf .ex)
          (.split .mass
            (.leaf .ex)
            (.leaf .j)))
        (.leaf .ex))
      (.split .prob
        (.leaf .j)
        (.split .mass
          (.split .prob
            (.leaf .k)
            (.split .arm
              (.split .mass
                (.leaf .ex)
                (.leaf .k))
              (.leaf .ex)))
          (.leaf .k)))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR01101 : FourDim.run testAt boxR01101 treeR01101=true := by decide +kernel

def boxR0110 : Region := ⟨⟨1,2,4⟩,⟨1,2,2⟩,⟨0,1,2⟩,⟨0,1,1⟩⟩
def treeR0110 : Channel.Grid Route := .split .gap treeR01100 treeR01101
theorem certR0110 : FourDim.run testAt boxR0110 treeR0110=true := by
  rw [treeR0110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR01100,certR01101⟩

def boxR0111 : Region := ⟨⟨1,2,4⟩,⟨1,2,2⟩,⟨1,2,2⟩,⟨0,1,1⟩⟩
def treeR0111 : Channel.Grid Route :=
  (.split .gap
    (.split .arm
      (.leaf .sqr)
      (.split .mass
        (.leaf .j)
        (.leaf .half)))
    (.split .mass
      (.split .arm
        (.split .mass
          (.leaf .j)
          (.leaf .lowc))
        (.leaf .j))
      (.leaf .lowc)))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR0111 : FourDim.run testAt boxR0111 treeR0111=true := by decide +kernel

def boxR011 : Region := ⟨⟨1,2,4⟩,⟨1,2,2⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩
def treeR011 : Channel.Grid Route := .split .mass treeR0110 treeR0111
theorem certR011 : FourDim.run testAt boxR011 treeR011=true := by
  rw [treeR011,FourDim.run,Bool.and_eq_true]
  exact ⟨certR0110,certR0111⟩

def boxR01 : Region := ⟨⟨1,2,4⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩
def treeR01 : Channel.Grid Route := .split .arm treeR010 treeR011
theorem certR01 : FourDim.run testAt boxR01 treeR01=true := by
  rw [treeR01,FourDim.run,Bool.and_eq_true]
  exact ⟨certR010,certR011⟩

def boxR0 : Region := ⟨⟨0,1,2⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩
def treeR0 : Channel.Grid Route := .split .prob treeR00 treeR01
theorem certR0 : FourDim.run testAt boxR0 treeR0=true := by
  rw [treeR0,FourDim.run,Bool.and_eq_true]
  exact ⟨certR00,certR01⟩

def boxR100 : Region := ⟨⟨1,2,2⟩,⟨0,1,4⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩
def treeR100 : Channel.Grid Route :=
  (.leaf .sm)
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR100 : FourDim.run testAt boxR100 treeR100=true := by decide +kernel

def boxR1010 : Region := ⟨⟨1,2,2⟩,⟨1,2,4⟩,⟨0,1,2⟩,⟨0,1,1⟩⟩
def treeR1010 : Channel.Grid Route :=
  (.split .gap
    (.leaf .bad)
    (.split .prob
      (.split .mass
        (.split .mass
          (.leaf .ex)
          (.leaf .k))
        (.split .gap
          (.leaf .sqr)
          (.split .prob
            (.split .arm
              (.split .gap
                (.leaf .low)
                (.leaf .lowc))
              (.split .mass
                (.leaf .k)
                (.split .gap
                  (.leaf .low)
                  (.leaf .lowc))))
            (.split .arm
              (.split .gap
                (.leaf .low)
                (.split .mass
                  (.split .gap
                    (.leaf .low)
                    (.leaf .lowc))
                  (.leaf .lowc)))
              (.split .mass
                (.split .arm
                  (.split .mass
                    (.leaf .k)
                    (.split .gap
                      (.leaf .low)
                      (.split .arm
                        (.leaf .lowc)
                        (.leaf .k))))
                  (.leaf .k))
                (.split .gap
                  (.leaf .low)
                  (.leaf .lowc)))))))
      (.split .mass
        (.leaf .k)
        (.split .gap
          (.leaf .bad)
          (.split .gap
            (.leaf .low)
            (.leaf .lowc))))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1010 : FourDim.run testAt boxR1010 treeR1010=true := by decide +kernel

def boxR1011 : Region := ⟨⟨1,2,2⟩,⟨1,2,4⟩,⟨1,2,2⟩,⟨0,1,1⟩⟩
def treeR1011 : Channel.Grid Route :=
  (.split .gap
    (.leaf .sqr)
    (.split .prob
      (.split .mass
        (.split .gap
          (.split .prob
            (.leaf .low)
            (.leaf .low))
          (.leaf .lowc))
        (.split .gap
          (.leaf .low)
          (.split .gap
            (.leaf .lowc)
            (.leaf .top))))
      (.split .gap
        (.leaf .low)
        (.split .prob
          (.split .mass
            (.leaf .lowc)
            (.split .gap
              (.leaf .lowc)
              (.split .gap
                (.leaf .lowc)
                (.leaf .top))))
          (.leaf .lowc)))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1011 : FourDim.run testAt boxR1011 treeR1011=true := by decide +kernel

def boxR101 : Region := ⟨⟨1,2,2⟩,⟨1,2,4⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩
def treeR101 : Channel.Grid Route := .split .mass treeR1010 treeR1011
theorem certR101 : FourDim.run testAt boxR101 treeR101=true := by
  rw [treeR101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1010,certR1011⟩

def boxR10 : Region := ⟨⟨1,2,2⟩,⟨0,1,2⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩
def treeR10 : Channel.Grid Route := .split .arm treeR100 treeR101
theorem certR10 : FourDim.run testAt boxR10 treeR10=true := by
  rw [treeR10,FourDim.run,Bool.and_eq_true]
  exact ⟨certR100,certR101⟩

def boxR1100 : Region := ⟨⟨1,2,2⟩,⟨1,2,2⟩,⟨0,1,4⟩,⟨0,1,1⟩⟩
def treeR1100 : Channel.Grid Route :=
  (.leaf .ex)
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1100 : FourDim.run testAt boxR1100 treeR1100=true := by decide +kernel

def boxR11010 : Region := ⟨⟨1,2,2⟩,⟨1,2,2⟩,⟨1,2,4⟩,⟨0,1,2⟩⟩
def treeR11010 : Channel.Grid Route :=
  (.split .prob
    (.split .arm
      (.split .gap
        (.leaf .bad)
        (.split .mass
          (.leaf .bad)
          (.leaf .sqr)))
      (.split .mass
        (.leaf .ex)
        (.split .gap
          (.split .arm
            (.leaf .bad)
            (.split .prob
              (.split .mass
                (.leaf .ex)
                (.split .prob
                  (.leaf .k)
                  (.split .arm
                    (.leaf .bad)
                    (.leaf .ex))))
              (.leaf .ex)))
          (.split .prob
            (.split .arm
              (.leaf .k)
              (.split .mass
                (.leaf .ex)
                (.split .prob
                  (.leaf .k)
                  (.split .arm
                    (.leaf .k)
                    (.leaf .ex)))))
            (.split .arm
              (.leaf .k)
              (.leaf .ex))))))
    (.split .arm
      (.leaf .bad)
      (.leaf .ex)))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR11010 : FourDim.run testAt boxR11010 treeR11010=true := by decide +kernel

def boxR11011000 : Region := ⟨⟨2,3,4⟩,⟨2,3,4⟩,⟨1,2,4⟩,⟨2,3,4⟩⟩
def treeR11011000 : Channel.Grid Route :=
  (.split .prob
    (.split .prob
      (.leaf .k)
      (.split .arm
        (.split .mass
          (.leaf .k)
          (.split .arm
            (.leaf .half)
            (.leaf .k)))
        (.split .mass
          (.split .arm
            (.leaf .k)
            (.leaf .ex))
          (.leaf .k))))
    (.split .arm
      (.split .mass
        (.leaf .k)
        (.split .gap
          (.leaf .sqr)
          (.split .prob
            (.split .arm
              (.leaf .half)
              (.split .arm
                (.leaf .half)
                (.leaf .k)))
            (.leaf .sqr))))
      (.split .mass
        (.leaf .ex)
        (.leaf .k))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR11011000 : FourDim.run testAt boxR11011000 treeR11011000=true := by decide +kernel

def boxR11011001 : Region := ⟨⟨2,3,4⟩,⟨2,3,4⟩,⟨1,2,4⟩,⟨3,4,4⟩⟩
def treeR11011001 : Channel.Grid Route :=
  (.split .prob
    (.split .prob
      (.leaf .k)
      (.split .arm
        (.split .mass
          (.leaf .k)
          (.split .arm
            (.split .gap
              (.leaf .low)
              (.leaf .lowc))
            (.leaf .k)))
        (.split .mass
          (.split .arm
            (.leaf .k)
            (.leaf .ex))
          (.leaf .k))))
    (.split .arm
      (.split .mass
        (.leaf .k)
        (.split .mass
          (.leaf .k)
          (.split .gap
            (.split .prob
              (.leaf .low)
              (.leaf .low))
            (.split .prob
              (.leaf .lowc)
              (.leaf .lowc)))))
      (.split .mass
        (.leaf .ex)
        (.leaf .k))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR11011001 : FourDim.run testAt boxR11011001 treeR11011001=true := by decide +kernel

def boxR1101100 : Region := ⟨⟨2,3,4⟩,⟨2,3,4⟩,⟨1,2,4⟩,⟨1,2,2⟩⟩
def treeR1101100 : Channel.Grid Route := .split .gap treeR11011000 treeR11011001
theorem certR1101100 : FourDim.run testAt boxR1101100 treeR1101100=true := by
  rw [treeR1101100,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11011000,certR11011001⟩

def boxR1101101 : Region := ⟨⟨2,3,4⟩,⟨3,4,4⟩,⟨1,2,4⟩,⟨1,2,2⟩⟩
def treeR1101101 : Channel.Grid Route :=
  (.split .mass
    (.leaf .ex)
    (.split .gap
      (.split .prob
        (.split .arm
          (.leaf .k)
          (.split .mass
            (.leaf .ex)
            (.split .prob
              (.leaf .k)
              (.split .arm
                (.leaf .k)
                (.leaf .ex)))))
        (.split .arm
          (.leaf .k)
          (.leaf .ex)))
      (.split .prob
        (.split .arm
          (.leaf .k)
          (.split .mass
            (.leaf .ex)
            (.split .prob
              (.leaf .k)
              (.split .arm
                (.leaf .k)
                (.leaf .ex)))))
        (.split .arm
          (.leaf .k)
          (.leaf .ex)))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1101101 : FourDim.run testAt boxR1101101 treeR1101101=true := by decide +kernel

def boxR110110 : Region := ⟨⟨2,3,4⟩,⟨1,2,2⟩,⟨1,2,4⟩,⟨1,2,2⟩⟩
def treeR110110 : Channel.Grid Route := .split .arm treeR1101100 treeR1101101
theorem certR110110 : FourDim.run testAt boxR110110 treeR110110=true := by
  rw [treeR110110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1101100,certR1101101⟩

def boxR110111 : Region := ⟨⟨3,4,4⟩,⟨1,2,2⟩,⟨1,2,4⟩,⟨1,2,2⟩⟩
def treeR110111 : Channel.Grid Route :=
  (.split .arm
    (.split .gap
      (.leaf .sqr)
      (.split .prob
        (.split .arm
          (.split .mass
            (.leaf .ex)
            (.split .mass
              (.leaf .k)
              (.leaf .lowc)))
          (.leaf .j))
        (.leaf .j)))
    (.leaf .ex))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR110111 : FourDim.run testAt boxR110111 treeR110111=true := by decide +kernel

def boxR11011 : Region := ⟨⟨1,2,2⟩,⟨1,2,2⟩,⟨1,2,4⟩,⟨1,2,2⟩⟩
def treeR11011 : Channel.Grid Route := .split .prob treeR110110 treeR110111
theorem certR11011 : FourDim.run testAt boxR11011 treeR11011=true := by
  rw [treeR11011,FourDim.run,Bool.and_eq_true]
  exact ⟨certR110110,certR110111⟩

def boxR1101 : Region := ⟨⟨1,2,2⟩,⟨1,2,2⟩,⟨1,2,4⟩,⟨0,1,1⟩⟩
def treeR1101 : Channel.Grid Route := .split .gap treeR11010 treeR11011
theorem certR1101 : FourDim.run testAt boxR1101 treeR1101=true := by
  rw [treeR1101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11010,certR11011⟩

def boxR110 : Region := ⟨⟨1,2,2⟩,⟨1,2,2⟩,⟨0,1,2⟩,⟨0,1,1⟩⟩
def treeR110 : Channel.Grid Route := .split .mass treeR1100 treeR1101
theorem certR110 : FourDim.run testAt boxR110 treeR110=true := by
  rw [treeR110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1100,certR1101⟩

def boxR111000 : Region := ⟨⟨2,3,4⟩,⟨2,3,4⟩,⟨1,2,2⟩,⟨0,1,2⟩⟩
def treeR111000 : Channel.Grid Route :=
  (.split .mass
    (.leaf .sqr)
    (.leaf .half))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR111000 : FourDim.run testAt boxR111000 treeR111000=true := by decide +kernel

def boxR1110010 : Region := ⟨⟨2,3,4⟩,⟨3,4,4⟩,⟨2,3,4⟩,⟨0,1,2⟩⟩
def treeR1110010 : Channel.Grid Route :=
  (.split .gap
    (.split .arm
      (.leaf .bad)
      (.split .prob
        (.split .mass
          (.leaf .k)
          (.split .prob
            (.leaf .j)
            (.split .arm
              (.split .arm
                (.leaf .bad)
                (.leaf .k))
              (.leaf .j))))
        (.split .arm
          (.leaf .bad)
          (.leaf .k))))
    (.split .prob
      (.split .mass
        (.leaf .k)
        (.split .arm
          (.leaf .half)
          (.split .prob
            (.leaf .j)
            (.split .arm
              (.split .arm
                (.leaf .half)
                (.leaf .k))
              (.leaf .j)))))
      (.split .mass
        (.leaf .k)
        (.split .arm
          (.leaf .half)
          (.split .prob
            (.split .arm
              (.split .arm
                (.leaf .half)
                (.leaf .k))
              (.leaf .j))
            (.leaf .k))))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1110010 : FourDim.run testAt boxR1110010 treeR1110010=true := by decide +kernel

def boxR111001100 : Region := ⟨⟨2,3,4⟩,⟨6,7,8⟩,⟨3,4,4⟩,⟨0,1,4⟩⟩
def treeR111001100 : Channel.Grid Route :=
  (.leaf .sqr)
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR111001100 : FourDim.run testAt boxR111001100 treeR111001100=true := by decide +kernel

def boxR1110011010 : Region := ⟨⟨4,5,8⟩,⟨7,8,8⟩,⟨3,4,4⟩,⟨0,1,4⟩⟩
def treeR1110011010 : Channel.Grid Route :=
  (.split .arm
    (.leaf .sqr)
    (.split .mass
      (.split .prob
        (.leaf .j)
        (.split .gap
          (.split .arm
            (.leaf .bad)
            (.split .mass
              (.leaf .j)
              (.split .prob
                (.leaf .j)
                (.split .mass
                  (.leaf .j)
                  (.split .gap
                    (.split .arm
                      (.leaf .bad)
                      (.leaf .j))
                    (.leaf .sqr))))))
          (.split .mass
            (.split .arm
              (.leaf .sqr)
              (.leaf .j))
            (.leaf .sqr))))
      (.split .gap
        (.split .gap
          (.leaf .near)
          (.leaf .sqr))
        (.leaf .sqr))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1110011010 : FourDim.run testAt boxR1110011010 treeR1110011010=true := by decide +kernel

def boxR11100110110 : Region := ⟨⟨5,6,8⟩,⟨7,8,8⟩,⟨6,7,8⟩,⟨0,1,4⟩⟩
def treeR11100110110 : Channel.Grid Route :=
  (.split .gap
    (.split .arm
      (.leaf .bad)
      (.split .arm
        (.leaf .bad)
        (.split .prob
          (.split .mass
            (.leaf .j)
            (.split .mass
              (.leaf .k)
              (.split .arm
                (.split .gap
                  (.leaf .bad)
                  (.leaf .sqr))
                (.leaf .j))))
          (.leaf .j))))
    (.split .prob
      (.split .arm
        (.leaf .sqr)
        (.split .mass
          (.split .arm
            (.leaf .sqr)
            (.leaf .j))
          (.leaf .sqr)))
      (.leaf .sqr)))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR11100110110 : FourDim.run testAt boxR11100110110 treeR11100110110=true := by decide +kernel

def boxR11100110111 : Region := ⟨⟨5,6,8⟩,⟨7,8,8⟩,⟨7,8,8⟩,⟨0,1,4⟩⟩
def treeR11100110111 : Channel.Grid Route :=
  (.split .gap
    (.split .arm
      (.leaf .bad)
      (.split .gap
        (.split .arm
          (.leaf .bad)
          (.split .arm
            (.leaf .bad)
            (.split .arm
              (.leaf .bad)
              (.split .prob
                (.split .mass
                  (.split .mass
                    (.leaf .j)
                    (.split .prob
                      (.leaf .near)
                      (.split .arm
                        (.leaf .bad)
                        (.leaf .j))))
                  (.split .prob
                    (.leaf .near)
                    (.split .mass
                      (.split .prob
                        (.leaf .near)
                        (.leaf .j))
                      (.leaf .near))))
                (.leaf .j)))))
        (.leaf .sqr)))
    (.leaf .sqr))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR11100110111 : FourDim.run testAt boxR11100110111 treeR11100110111=true := by decide +kernel

def boxR1110011011 : Region := ⟨⟨5,6,8⟩,⟨7,8,8⟩,⟨3,4,4⟩,⟨0,1,4⟩⟩
def treeR1110011011 : Channel.Grid Route := .split .mass treeR11100110110 treeR11100110111
theorem certR1110011011 : FourDim.run testAt boxR1110011011 treeR1110011011=true := by
  rw [treeR1110011011,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11100110110,certR11100110111⟩

def boxR111001101 : Region := ⟨⟨2,3,4⟩,⟨7,8,8⟩,⟨3,4,4⟩,⟨0,1,4⟩⟩
def treeR111001101 : Channel.Grid Route := .split .prob treeR1110011010 treeR1110011011
theorem certR111001101 : FourDim.run testAt boxR111001101 treeR111001101=true := by
  rw [treeR111001101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1110011010,certR1110011011⟩

def boxR11100110 : Region := ⟨⟨2,3,4⟩,⟨3,4,4⟩,⟨3,4,4⟩,⟨0,1,4⟩⟩
def treeR11100110 : Channel.Grid Route := .split .arm treeR111001100 treeR111001101
theorem certR11100110 : FourDim.run testAt boxR11100110 treeR11100110=true := by
  rw [treeR11100110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111001100,certR111001101⟩

def boxR111001110 : Region := ⟨⟨4,5,8⟩,⟨3,4,4⟩,⟨3,4,4⟩,⟨1,2,4⟩⟩
def treeR111001110 : Channel.Grid Route :=
  (.split .gap
    (.leaf .half)
    (.split .mass
      (.split .arm
        (.leaf .half)
        (.split .prob
          (.leaf .half)
          (.split .arm
            (.leaf .half)
            (.split .mass
              (.split .prob
                (.leaf .j)
                (.split .arm
                  (.split .arm
                    (.leaf .half)
                    (.leaf .k))
                  (.leaf .j)))
              (.split .gap
                (.leaf .half)
                (.split .prob
                  (.leaf .low)
                  (.split .arm
                    (.leaf .low)
                    (.split .mass
                      (.leaf .j)
                      (.leaf .low)))))))))
      (.leaf .low)))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR111001110 : FourDim.run testAt boxR111001110 treeR111001110=true := by decide +kernel

def boxR111001111 : Region := ⟨⟨5,6,8⟩,⟨3,4,4⟩,⟨3,4,4⟩,⟨1,2,4⟩⟩
def treeR111001111 : Channel.Grid Route :=
  (.split .gap
    (.leaf .half)
    (.split .mass
      (.split .arm
        (.leaf .half)
        (.split .prob
          (.split .arm
            (.split .prob
              (.leaf .half)
              (.leaf .half))
            (.split .mass
              (.split .arm
                (.split .gap
                  (.leaf .half)
                  (.split .mass
                    (.leaf .k)
                    (.split .gap
                      (.leaf .half)
                      (.split .mass
                        (.leaf .k)
                        (.leaf .low)))))
                (.leaf .j))
              (.split .gap
                (.leaf .half)
                (.split .arm
                  (.leaf .low)
                  (.split .mass
                    (.leaf .k)
                    (.leaf .low))))))
          (.split .arm
            (.leaf .half)
            (.split .arm
              (.leaf .half)
              (.leaf .j)))))
      (.leaf .low)))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR111001111 : FourDim.run testAt boxR111001111 treeR111001111=true := by decide +kernel

def boxR11100111 : Region := ⟨⟨2,3,4⟩,⟨3,4,4⟩,⟨3,4,4⟩,⟨1,2,4⟩⟩
def treeR11100111 : Channel.Grid Route := .split .prob treeR111001110 treeR111001111
theorem certR11100111 : FourDim.run testAt boxR11100111 treeR11100111=true := by
  rw [treeR11100111,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111001110,certR111001111⟩

def boxR1110011 : Region := ⟨⟨2,3,4⟩,⟨3,4,4⟩,⟨3,4,4⟩,⟨0,1,2⟩⟩
def treeR1110011 : Channel.Grid Route := .split .gap treeR11100110 treeR11100111
theorem certR1110011 : FourDim.run testAt boxR1110011 treeR1110011=true := by
  rw [treeR1110011,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11100110,certR11100111⟩

def boxR111001 : Region := ⟨⟨2,3,4⟩,⟨3,4,4⟩,⟨1,2,2⟩,⟨0,1,2⟩⟩
def treeR111001 : Channel.Grid Route := .split .mass treeR1110010 treeR1110011
theorem certR111001 : FourDim.run testAt boxR111001 treeR111001=true := by
  rw [treeR111001,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1110010,certR1110011⟩

def boxR11100 : Region := ⟨⟨2,3,4⟩,⟨1,2,2⟩,⟨1,2,2⟩,⟨0,1,2⟩⟩
def treeR11100 : Channel.Grid Route := .split .arm treeR111000 treeR111001
theorem certR11100 : FourDim.run testAt boxR11100 treeR11100=true := by
  rw [treeR11100,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111000,certR111001⟩

def boxR11101 : Region := ⟨⟨3,4,4⟩,⟨1,2,2⟩,⟨1,2,2⟩,⟨0,1,2⟩⟩
def treeR11101 : Channel.Grid Route :=
  (.split .arm
    (.leaf .bad)
    (.split .mass
      (.split .arm
        (.leaf .sqr)
        (.leaf .j))
      (.leaf .half)))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR11101 : FourDim.run testAt boxR11101 treeR11101=true := by decide +kernel

def boxR1110 : Region := ⟨⟨1,2,2⟩,⟨1,2,2⟩,⟨1,2,2⟩,⟨0,1,2⟩⟩
def treeR1110 : Channel.Grid Route := .split .prob treeR11100 treeR11101
theorem certR1110 : FourDim.run testAt boxR1110 treeR1110=true := by
  rw [treeR1110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11100,certR11101⟩

def boxR11110000 : Region := ⟨⟨2,3,4⟩,⟨2,3,4⟩,⟨2,3,4⟩,⟨2,3,4⟩⟩
def treeR11110000 : Channel.Grid Route :=
  (.split .prob
    (.split .gap
      (.leaf .half)
      (.split .arm
        (.leaf .low)
        (.split .mass
          (.split .prob
            (.leaf .low)
            (.split .arm
              (.split .gap
                (.leaf .half)
                (.leaf .low))
              (.split .mass
                (.leaf .k)
                (.split .mass
                  (.leaf .k)
                  (.leaf .low)))))
          (.leaf .low))))
    (.split .gap
      (.leaf .half)
      (.split .arm
        (.leaf .low)
        (.split .mass
          (.split .prob
            (.split .arm
              (.split .gap
                (.leaf .half)
                (.leaf .low))
              (.split .mass
                (.leaf .k)
                (.split .gap
                  (.split .gap
                    (.leaf .half)
                    (.leaf .low))
                  (.leaf .low))))
            (.split .arm
              (.leaf .low)
              (.split .mass
                (.leaf .k)
                (.leaf .low))))
          (.leaf .low)))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR11110000 : FourDim.run testAt boxR11110000 treeR11110000=true := by decide +kernel

def boxR11110001 : Region := ⟨⟨2,3,4⟩,⟨2,3,4⟩,⟨2,3,4⟩,⟨3,4,4⟩⟩
def treeR11110001 : Channel.Grid Route :=
  (.split .mass
    (.split .prob
      (.split .gap
        (.split .arm
          (.leaf .low)
          (.split .prob
            (.leaf .low)
            (.split .arm
              (.leaf .low)
              (.split .mass
                (.leaf .k)
                (.split .mass
                  (.leaf .k)
                  (.leaf .lowc))))))
        (.leaf .lowc))
      (.split .arm
        (.split .gap
          (.split .prob
            (.leaf .low)
            (.leaf .low))
          (.leaf .lowc))
        (.split .gap
          (.split .prob
            (.split .arm
              (.split .gap
                (.leaf .low)
                (.split .gap
                  (.leaf .low)
                  (.leaf .lowc)))
              (.split .mass
                (.leaf .k)
                (.split .gap
                  (.leaf .low)
                  (.leaf .lowc))))
            (.split .gap
              (.leaf .low)
              (.split .mass
                (.split .arm
                  (.leaf .low)
                  (.leaf .k))
                (.leaf .lowc))))
          (.split .arm
            (.leaf .lowc)
            (.split .mass
              (.leaf .k)
              (.leaf .lowc))))))
    (.leaf .lowc))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR11110001 : FourDim.run testAt boxR11110001 treeR11110001=true := by decide +kernel

def boxR1111000 : Region := ⟨⟨2,3,4⟩,⟨2,3,4⟩,⟨2,3,4⟩,⟨1,2,2⟩⟩
def treeR1111000 : Channel.Grid Route := .split .gap treeR11110000 treeR11110001
theorem certR1111000 : FourDim.run testAt boxR1111000 treeR1111000=true := by
  rw [treeR1111000,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11110000,certR11110001⟩

def boxR1111001 : Region := ⟨⟨2,3,4⟩,⟨2,3,4⟩,⟨3,4,4⟩,⟨1,2,2⟩⟩
def treeR1111001 : Channel.Grid Route :=
  (.split .gap
    (.leaf .low)
    (.split .prob
      (.leaf .lowc)
      (.split .mass
        (.leaf .lowc)
        (.split .gap
          (.leaf .lowc)
          (.leaf .top)))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1111001 : FourDim.run testAt boxR1111001 treeR1111001=true := by decide +kernel

def boxR111100 : Region := ⟨⟨2,3,4⟩,⟨2,3,4⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩
def treeR111100 : Channel.Grid Route := .split .mass treeR1111000 treeR1111001
theorem certR111100 : FourDim.run testAt boxR111100 treeR111100=true := by
  rw [treeR111100,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111000,certR1111001⟩

def boxR111101000 : Region := ⟨⟨4,5,8⟩,⟨3,4,4⟩,⟨2,3,4⟩,⟨2,3,4⟩⟩
def treeR111101000 : Channel.Grid Route :=
  (.split .mass
    (.leaf .k)
    (.split .arm
      (.split .gap
        (.split .prob
          (.leaf .half)
          (.split .gap
            (.leaf .half)
            (.split .mass
              (.split .arm
                (.leaf .half)
                (.leaf .k))
              (.leaf .low))))
        (.split .prob
          (.leaf .low)
          (.split .arm
            (.leaf .low)
            (.split .mass
              (.leaf .k)
              (.leaf .low)))))
      (.split .prob
        (.leaf .j)
        (.split .arm
          (.split .mass
            (.leaf .k)
            (.split .prob
              (.leaf .j)
              (.split .arm
                (.split .gap
                  (.split .mass
                    (.leaf .k)
                    (.split .mass
                      (.leaf .k)
                      (.leaf .low)))
                  (.leaf .low))
                (.leaf .k))))
          (.leaf .j)))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR111101000 : FourDim.run testAt boxR111101000 treeR111101000=true := by decide +kernel

def boxR1111010010 : Region := ⟨⟨5,6,8⟩,⟨3,4,4⟩,⟨4,5,8⟩,⟨2,3,4⟩⟩
def treeR1111010010 : Channel.Grid Route :=
  (.leaf .k)
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1111010010 : FourDim.run testAt boxR1111010010 treeR1111010010=true := by decide +kernel

def boxR11110100110 : Region := ⟨⟨5,6,8⟩,⟨6,7,8⟩,⟨5,6,8⟩,⟨2,3,4⟩⟩
def treeR11110100110 : Channel.Grid Route :=
  (.split .gap
    (.split .prob
      (.split .arm
        (.split .mass
          (.split .gap
            (.leaf .half)
            (.split .mass
              (.leaf .half)
              (.leaf .low)))
          (.leaf .low))
        (.split .mass
          (.split .arm
            (.split .gap
              (.leaf .half)
              (.split .mass
                (.leaf .k)
                (.split .arm
                  (.leaf .low)
                  (.leaf .k))))
            (.leaf .k))
          (.split .gap
            (.leaf .half)
            (.leaf .low))))
      (.split .arm
        (.leaf .half)
        (.split .mass
          (.leaf .k)
          (.split .gap
            (.leaf .half)
            (.leaf .low)))))
    (.split .prob
      (.split .arm
        (.leaf .low)
        (.split .mass
          (.split .mass
            (.leaf .k)
            (.leaf .low))
          (.leaf .low)))
      (.leaf .low)))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR11110100110 : FourDim.run testAt boxR11110100110 treeR11110100110=true := by decide +kernel

def boxR11110100111 : Region := ⟨⟨5,6,8⟩,⟨7,8,8⟩,⟨5,6,8⟩,⟨2,3,4⟩⟩
def treeR11110100111 : Channel.Grid Route :=
  (.split .prob
    (.split .arm
      (.split .mass
        (.leaf .k)
        (.split .arm
          (.split .gap
            (.split .mass
              (.leaf .k)
              (.split .gap
                (.split .gap
                  (.leaf .half)
                  (.split .prob
                    (.leaf .low)
                    (.leaf .low)))
                (.leaf .low)))
            (.leaf .low))
          (.leaf .k)))
      (.leaf .j))
    (.leaf .k))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR11110100111 : FourDim.run testAt boxR11110100111 treeR11110100111=true := by decide +kernel

def boxR1111010011 : Region := ⟨⟨5,6,8⟩,⟨3,4,4⟩,⟨5,6,8⟩,⟨2,3,4⟩⟩
def treeR1111010011 : Channel.Grid Route := .split .arm treeR11110100110 treeR11110100111
theorem certR1111010011 : FourDim.run testAt boxR1111010011 treeR1111010011=true := by
  rw [treeR1111010011,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11110100110,certR11110100111⟩

def boxR111101001 : Region := ⟨⟨5,6,8⟩,⟨3,4,4⟩,⟨2,3,4⟩,⟨2,3,4⟩⟩
def treeR111101001 : Channel.Grid Route := .split .mass treeR1111010010 treeR1111010011
theorem certR111101001 : FourDim.run testAt boxR111101001 treeR111101001=true := by
  rw [treeR111101001,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111010010,certR1111010011⟩

def boxR11110100 : Region := ⟨⟨2,3,4⟩,⟨3,4,4⟩,⟨2,3,4⟩,⟨2,3,4⟩⟩
def treeR11110100 : Channel.Grid Route := .split .prob treeR111101000 treeR111101001
theorem certR11110100 : FourDim.run testAt boxR11110100 treeR11110100=true := by
  rw [treeR11110100,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111101000,certR111101001⟩

def boxR111101010 : Region := ⟨⟨4,5,8⟩,⟨3,4,4⟩,⟨2,3,4⟩,⟨3,4,4⟩⟩
def treeR111101010 : Channel.Grid Route :=
  (.split .mass
    (.leaf .k)
    (.split .arm
      (.split .gap
        (.split .prob
          (.leaf .lowc)
          (.split .arm
            (.leaf .lowc)
            (.split .mass
              (.leaf .k)
              (.leaf .lowc))))
        (.leaf .lowc))
      (.split .prob
        (.leaf .j)
        (.split .arm
          (.split .mass
            (.leaf .k)
            (.leaf .lowc))
          (.leaf .j)))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR111101010 : FourDim.run testAt boxR111101010 treeR111101010=true := by decide +kernel

def boxR111101011 : Region := ⟨⟨5,6,8⟩,⟨3,4,4⟩,⟨2,3,4⟩,⟨3,4,4⟩⟩
def treeR111101011 : Channel.Grid Route :=
  (.split .mass
    (.leaf .k)
    (.split .arm
      (.split .gap
        (.split .mass
          (.split .prob
            (.split .gap
              (.split .arm
                (.leaf .low)
                (.split .arm
                  (.split .arm
                    (.leaf .low)
                    (.leaf .k))
                  (.leaf .k)))
              (.leaf .lowc))
            (.split .arm
              (.leaf .lowc)
              (.leaf .k)))
          (.leaf .lowc))
        (.leaf .lowc))
      (.split .prob
        (.split .arm
          (.split .gap
            (.split .mass
              (.leaf .k)
              (.split .arm
                (.leaf .lowc)
                (.leaf .k)))
            (.leaf .lowc))
          (.leaf .j))
        (.leaf .k))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR111101011 : FourDim.run testAt boxR111101011 treeR111101011=true := by decide +kernel

def boxR11110101 : Region := ⟨⟨2,3,4⟩,⟨3,4,4⟩,⟨2,3,4⟩,⟨3,4,4⟩⟩
def treeR11110101 : Channel.Grid Route := .split .prob treeR111101010 treeR111101011
theorem certR11110101 : FourDim.run testAt boxR11110101 treeR11110101=true := by
  rw [treeR11110101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111101010,certR111101011⟩

def boxR1111010 : Region := ⟨⟨2,3,4⟩,⟨3,4,4⟩,⟨2,3,4⟩,⟨1,2,2⟩⟩
def treeR1111010 : Channel.Grid Route := .split .gap treeR11110100 treeR11110101
theorem certR1111010 : FourDim.run testAt boxR1111010 treeR1111010=true := by
  rw [treeR1111010,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11110100,certR11110101⟩

def boxR111101100 : Region := ⟨⟨2,3,4⟩,⟨6,7,8⟩,⟨3,4,4⟩,⟨2,3,4⟩⟩
def treeR111101100 : Channel.Grid Route :=
  (.leaf .low)
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR111101100 : FourDim.run testAt boxR111101100 treeR111101100=true := by decide +kernel

def boxR1111011010 : Region := ⟨⟨4,5,8⟩,⟨7,8,8⟩,⟨3,4,4⟩,⟨2,3,4⟩⟩
def treeR1111011010 : Channel.Grid Route :=
  (.split .mass
    (.split .prob
      (.leaf .low)
      (.split .mass
        (.split .gap
          (.split .arm
            (.split .gap
              (.split .prob
                (.leaf .low)
                (.split .arm
                  (.leaf .low)
                  (.split .mass
                    (.split .arm
                      (.leaf .low)
                      (.leaf .k))
                    (.leaf .low))))
              (.leaf .low))
            (.split .prob
              (.leaf .j)
              (.split .arm
                (.split .mass
                  (.leaf .j)
                  (.leaf .low))
                (.leaf .j))))
          (.split .arm
            (.leaf .low)
            (.split .arm
              (.leaf .low)
              (.leaf .j))))
        (.leaf .low)))
    (.leaf .low))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1111011010 : FourDim.run testAt boxR1111011010 treeR1111011010=true := by decide +kernel

def boxR1111011011 : Region := ⟨⟨5,6,8⟩,⟨7,8,8⟩,⟨3,4,4⟩,⟨2,3,4⟩⟩
def treeR1111011011 : Channel.Grid Route :=
  (.split .mass
    (.split .mass
      (.split .gap
        (.split .prob
          (.split .arm
            (.split .gap
              (.split .arm
                (.leaf .low)
                (.split .mass
                  (.split .arm
                    (.leaf .low)
                    (.leaf .k))
                  (.leaf .low)))
              (.leaf .low))
            (.split .arm
              (.split .mass
                (.leaf .k)
                (.leaf .low))
              (.leaf .j)))
          (.split .arm
            (.leaf .low)
            (.leaf .j)))
        (.split .prob
          (.split .arm
            (.leaf .low)
            (.split .arm
              (.leaf .low)
              (.leaf .j)))
          (.leaf .low)))
      (.leaf .low))
    (.leaf .low))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1111011011 : FourDim.run testAt boxR1111011011 treeR1111011011=true := by decide +kernel

def boxR111101101 : Region := ⟨⟨2,3,4⟩,⟨7,8,8⟩,⟨3,4,4⟩,⟨2,3,4⟩⟩
def treeR111101101 : Channel.Grid Route := .split .prob treeR1111011010 treeR1111011011
theorem certR111101101 : FourDim.run testAt boxR111101101 treeR111101101=true := by
  rw [treeR111101101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111011010,certR1111011011⟩

def boxR11110110 : Region := ⟨⟨2,3,4⟩,⟨3,4,4⟩,⟨3,4,4⟩,⟨2,3,4⟩⟩
def treeR11110110 : Channel.Grid Route := .split .arm treeR111101100 treeR111101101
theorem certR11110110 : FourDim.run testAt boxR11110110 treeR11110110=true := by
  rw [treeR11110110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111101100,certR111101101⟩

def boxR11110111 : Region := ⟨⟨2,3,4⟩,⟨3,4,4⟩,⟨3,4,4⟩,⟨3,4,4⟩⟩
def treeR11110111 : Channel.Grid Route :=
  (.split .prob
    (.leaf .lowc)
    (.split .mass
      (.leaf .lowc)
      (.split .gap
        (.leaf .lowc)
        (.split .gap
          (.leaf .lowc)
          (.leaf .top)))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR11110111 : FourDim.run testAt boxR11110111 treeR11110111=true := by decide +kernel

def boxR1111011 : Region := ⟨⟨2,3,4⟩,⟨3,4,4⟩,⟨3,4,4⟩,⟨1,2,2⟩⟩
def treeR1111011 : Channel.Grid Route := .split .gap treeR11110110 treeR11110111
theorem certR1111011 : FourDim.run testAt boxR1111011 treeR1111011=true := by
  rw [treeR1111011,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11110110,certR11110111⟩

def boxR111101 : Region := ⟨⟨2,3,4⟩,⟨3,4,4⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩
def treeR111101 : Channel.Grid Route := .split .mass treeR1111010 treeR1111011
theorem certR111101 : FourDim.run testAt boxR111101 treeR111101=true := by
  rw [treeR111101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111010,certR1111011⟩

def boxR11110 : Region := ⟨⟨2,3,4⟩,⟨1,2,2⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩
def treeR11110 : Channel.Grid Route := .split .arm treeR111100 treeR111101
theorem certR11110 : FourDim.run testAt boxR11110 treeR11110=true := by
  rw [treeR11110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111100,certR111101⟩

def boxR11111 : Region := ⟨⟨3,4,4⟩,⟨1,2,2⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩
def treeR11111 : Channel.Grid Route :=
  (.split .prob
    (.split .arm
      (.split .gap
        (.leaf .low)
        (.split .mass
          (.leaf .lowc)
          (.split .mass
            (.leaf .lowc)
            (.split .gap
              (.leaf .lowc)
              (.split .gap
                (.leaf .lowc)
                (.leaf .top))))))
      (.split .mass
        (.split .arm
          (.split .mass
            (.leaf .j)
            (.split .gap
              (.leaf .low)
              (.leaf .lowc)))
          (.leaf .j))
        (.split .gap
          (.leaf .low)
          (.leaf .lowc))))
    (.leaf .lowc))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR11111 : FourDim.run testAt boxR11111 treeR11111=true := by decide +kernel

def boxR1111 : Region := ⟨⟨1,2,2⟩,⟨1,2,2⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩
def treeR1111 : Channel.Grid Route := .split .prob treeR11110 treeR11111
theorem certR1111 : FourDim.run testAt boxR1111 treeR1111=true := by
  rw [treeR1111,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11110,certR11111⟩

def boxR111 : Region := ⟨⟨1,2,2⟩,⟨1,2,2⟩,⟨1,2,2⟩,⟨0,1,1⟩⟩
def treeR111 : Channel.Grid Route := .split .gap treeR1110 treeR1111
theorem certR111 : FourDim.run testAt boxR111 treeR111=true := by
  rw [treeR111,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1110,certR1111⟩

def boxR11 : Region := ⟨⟨1,2,2⟩,⟨1,2,2⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩
def treeR11 : Channel.Grid Route := .split .mass treeR110 treeR111
theorem certR11 : FourDim.run testAt boxR11 treeR11=true := by
  rw [treeR11,FourDim.run,Bool.and_eq_true]
  exact ⟨certR110,certR111⟩

def boxR1 : Region := ⟨⟨1,2,2⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩
def treeR1 : Channel.Grid Route := .split .arm treeR10 treeR11
theorem certR1 : FourDim.run testAt boxR1 treeR1=true := by
  rw [treeR1,FourDim.run,Bool.and_eq_true]
  exact ⟨certR10,certR11⟩

def boxR : Region := ⟨⟨0,1,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩
def treeR : Channel.Grid Route := .split .prob treeR0 treeR1
theorem certR : FourDim.run testAt boxR treeR=true := by
  rw [treeR,FourDim.run,Bool.and_eq_true]
  exact ⟨certR0,certR1⟩


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Equal
