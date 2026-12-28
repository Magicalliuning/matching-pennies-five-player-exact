import OneHighGrid
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.OneHigh
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {r : Triangle} {t : Tab} {b : Bool} {F G : Kernel}
  {s x y z m n v' h k l D K M w : ℝ}
open FourDim

def boxR0 : Region := ⟨⟨0,1,1⟩,⟨0,1,1⟩,⟨0,1,2⟩,⟨0,1,1⟩⟩
def treeR0 : Channel.Grid Route :=
  (.leaf .low)
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR0 : FourDim.run testAt boxR0 treeR0=true := by decide +kernel

def boxR100 : Region := ⟨⟨0,1,4⟩,⟨0,1,1⟩,⟨1,2,2⟩,⟨0,1,1⟩⟩
def treeR100 : Channel.Grid Route :=
  (.leaf .small)
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR100 : FourDim.run testAt boxR100 treeR100=true := by decide +kernel

def boxR1010 : Region := ⟨⟨1,2,4⟩,⟨0,1,2⟩,⟨1,2,2⟩,⟨0,1,1⟩⟩
def treeR1010 : Channel.Grid Route :=
  (.split .gap
    (.split .arm
      (.leaf .half)
      (.split .mass
        (.leaf .half)
        (.split .gap
          (.split .prob
            (.leaf .low)
            (.leaf .half))
          (.leaf .low))))
    (.leaf .low))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1010 : FourDim.run testAt boxR1010 treeR1010=true := by decide +kernel

def boxR101100 : Region := ⟨⟨1,2,4⟩,⟨2,3,4⟩,⟨1,2,2⟩,⟨0,1,2⟩⟩
def treeR101100 : Channel.Grid Route :=
  (.split .mass
    (.split .gap
      (.split .gap
        (.leaf .none)
        (.leaf .low))
      (.leaf .low))
    (.split .gap
      (.leaf .middleH)
      (.leaf .low)))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR101100 : FourDim.run testAt boxR101100 treeR101100=true := by decide +kernel

def boxR10110100 : Region := ⟨⟨1,2,4⟩,⟨3,4,4⟩,⟨2,3,4⟩,⟨0,1,4⟩⟩
def treeR10110100 : Channel.Grid Route :=
  (.split .mass
    (.split .gap
      (.leaf .none)
      (.leaf .low))
    (.leaf .middleH))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR10110100 : FourDim.run testAt boxR10110100 treeR10110100=true := by decide +kernel

def boxR101101010 : Region := ⟨⟨1,2,4⟩,⟨6,7,8⟩,⟨2,3,4⟩,⟨1,2,4⟩⟩
def treeR101101010 : Channel.Grid Route :=
  (.leaf .low)
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR101101010 : FourDim.run testAt boxR101101010 treeR101101010=true := by decide +kernel

def boxR1011010110 : Region := ⟨⟨1,2,4⟩,⟨7,8,8⟩,⟨4,5,8⟩,⟨1,2,4⟩⟩
def treeR1011010110 : Channel.Grid Route :=
  (.leaf .low)
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1011010110 : FourDim.run testAt boxR1011010110 treeR1011010110=true := by decide +kernel

def boxR10110101110 : Region := ⟨⟨1,2,4⟩,⟨7,8,8⟩,⟨5,6,8⟩,⟨2,3,8⟩⟩
def treeR10110101110 : Channel.Grid Route :=
  (.leaf .middleH)
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR10110101110 : FourDim.run testAt boxR10110101110 treeR10110101110=true := by decide +kernel

def boxR101101011110 : Region := ⟨⟨1,2,4⟩,⟨14,15,16⟩,⟨5,6,8⟩,⟨3,4,8⟩⟩
def treeR101101011110 : Channel.Grid Route :=
  (.leaf .low)
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR101101011110 : FourDim.run testAt boxR101101011110 treeR101101011110=true := by decide +kernel

def boxR1011010111110 : Region := ⟨⟨1,2,4⟩,⟨15,16,16⟩,⟨10,11,16⟩,⟨3,4,8⟩⟩
def treeR1011010111110 : Channel.Grid Route :=
  (.leaf .low)
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1011010111110 : FourDim.run testAt boxR1011010111110 treeR1011010111110=true := by decide +kernel

def boxR1011010111111000 : Region := ⟨⟨2,3,8⟩,⟨30,31,32⟩,⟨11,12,16⟩,⟨6,7,16⟩⟩
def treeR1011010111111000 : Channel.Grid Route :=
  (.leaf .low)
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1011010111111000 : FourDim.run testAt boxR1011010111111000 treeR1011010111111000=true := by decide +kernel

def boxR10110101111110010 : Region := ⟨⟨4,5,16⟩,⟨31,32,32⟩,⟨11,12,16⟩,⟨6,7,16⟩⟩
def treeR10110101111110010 : Channel.Grid Route :=
  (.split .prob
    (.leaf .small)
    (.split .mass
      (.leaf .low)
      (.split .gap
        (.split .prob
          (.leaf .small)
          (.split .arm
            (.leaf .low)
            (.split .gap
              (.split .prob
                (.leaf .small)
                (.split .gap
                  (.leaf .middleH)
                  (.leaf .low)))
              (.leaf .low))))
        (.leaf .low))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR10110101111110010 : FourDim.run testAt boxR10110101111110010 treeR10110101111110010=true := by decide +kernel

def boxR10110101111110011 : Region := ⟨⟨5,6,16⟩,⟨31,32,32⟩,⟨11,12,16⟩,⟨6,7,16⟩⟩
def treeR10110101111110011 : Channel.Grid Route :=
  (.split .prob
    (.split .mass
      (.leaf .low)
      (.split .gap
        (.split .prob
          (.split .arm
            (.leaf .low)
            (.split .mass
              (.split .gap
                (.split .gap
                  (.leaf .middleH)
                  (.leaf .low))
                (.leaf .low))
              (.leaf .low)))
          (.leaf .low))
        (.leaf .low)))
    (.leaf .low))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR10110101111110011 : FourDim.run testAt boxR10110101111110011 treeR10110101111110011=true := by decide +kernel

def boxR1011010111111001 : Region := ⟨⟨2,3,8⟩,⟨31,32,32⟩,⟨11,12,16⟩,⟨6,7,16⟩⟩
def treeR1011010111111001 : Channel.Grid Route := .split .prob treeR10110101111110010 treeR10110101111110011
theorem certR1011010111111001 : FourDim.run testAt boxR1011010111111001 treeR1011010111111001=true := by
  rw [treeR1011010111111001,FourDim.run,Bool.and_eq_true]
  exact ⟨certR10110101111110010,certR10110101111110011⟩

def boxR101101011111100 : Region := ⟨⟨2,3,8⟩,⟨15,16,16⟩,⟨11,12,16⟩,⟨6,7,16⟩⟩
def treeR101101011111100 : Channel.Grid Route := .split .arm treeR1011010111111000 treeR1011010111111001
theorem certR101101011111100 : FourDim.run testAt boxR101101011111100 treeR101101011111100=true := by
  rw [treeR101101011111100,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1011010111111000,certR1011010111111001⟩

def boxR101101011111101 : Region := ⟨⟨2,3,8⟩,⟨15,16,16⟩,⟨11,12,16⟩,⟨7,8,16⟩⟩
def treeR101101011111101 : Channel.Grid Route :=
  (.leaf .low)
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR101101011111101 : FourDim.run testAt boxR101101011111101 treeR101101011111101=true := by decide +kernel

def boxR10110101111110 : Region := ⟨⟨2,3,8⟩,⟨15,16,16⟩,⟨11,12,16⟩,⟨3,4,8⟩⟩
def treeR10110101111110 : Channel.Grid Route := .split .gap treeR101101011111100 treeR101101011111101
theorem certR10110101111110 : FourDim.run testAt boxR10110101111110 treeR10110101111110=true := by
  rw [treeR10110101111110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR101101011111100,certR101101011111101⟩

def boxR10110101111111 : Region := ⟨⟨3,4,8⟩,⟨15,16,16⟩,⟨11,12,16⟩,⟨3,4,8⟩⟩
def treeR10110101111111 : Channel.Grid Route :=
  (.leaf .low)
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR10110101111111 : FourDim.run testAt boxR10110101111111 treeR10110101111111=true := by decide +kernel

def boxR1011010111111 : Region := ⟨⟨1,2,4⟩,⟨15,16,16⟩,⟨11,12,16⟩,⟨3,4,8⟩⟩
def treeR1011010111111 : Channel.Grid Route := .split .prob treeR10110101111110 treeR10110101111111
theorem certR1011010111111 : FourDim.run testAt boxR1011010111111 treeR1011010111111=true := by
  rw [treeR1011010111111,FourDim.run,Bool.and_eq_true]
  exact ⟨certR10110101111110,certR10110101111111⟩

def boxR101101011111 : Region := ⟨⟨1,2,4⟩,⟨15,16,16⟩,⟨5,6,8⟩,⟨3,4,8⟩⟩
def treeR101101011111 : Channel.Grid Route := .split .mass treeR1011010111110 treeR1011010111111
theorem certR101101011111 : FourDim.run testAt boxR101101011111 treeR101101011111=true := by
  rw [treeR101101011111,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1011010111110,certR1011010111111⟩

def boxR10110101111 : Region := ⟨⟨1,2,4⟩,⟨7,8,8⟩,⟨5,6,8⟩,⟨3,4,8⟩⟩
def treeR10110101111 : Channel.Grid Route := .split .arm treeR101101011110 treeR101101011111
theorem certR10110101111 : FourDim.run testAt boxR10110101111 treeR10110101111=true := by
  rw [treeR10110101111,FourDim.run,Bool.and_eq_true]
  exact ⟨certR101101011110,certR101101011111⟩

def boxR1011010111 : Region := ⟨⟨1,2,4⟩,⟨7,8,8⟩,⟨5,6,8⟩,⟨1,2,4⟩⟩
def treeR1011010111 : Channel.Grid Route := .split .gap treeR10110101110 treeR10110101111
theorem certR1011010111 : FourDim.run testAt boxR1011010111 treeR1011010111=true := by
  rw [treeR1011010111,FourDim.run,Bool.and_eq_true]
  exact ⟨certR10110101110,certR10110101111⟩

def boxR101101011 : Region := ⟨⟨1,2,4⟩,⟨7,8,8⟩,⟨2,3,4⟩,⟨1,2,4⟩⟩
def treeR101101011 : Channel.Grid Route := .split .mass treeR1011010110 treeR1011010111
theorem certR101101011 : FourDim.run testAt boxR101101011 treeR101101011=true := by
  rw [treeR101101011,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1011010110,certR1011010111⟩

def boxR10110101 : Region := ⟨⟨1,2,4⟩,⟨3,4,4⟩,⟨2,3,4⟩,⟨1,2,4⟩⟩
def treeR10110101 : Channel.Grid Route := .split .arm treeR101101010 treeR101101011
theorem certR10110101 : FourDim.run testAt boxR10110101 treeR10110101=true := by
  rw [treeR10110101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR101101010,certR101101011⟩

def boxR1011010 : Region := ⟨⟨1,2,4⟩,⟨3,4,4⟩,⟨2,3,4⟩,⟨0,1,2⟩⟩
def treeR1011010 : Channel.Grid Route := .split .gap treeR10110100 treeR10110101
theorem certR1011010 : FourDim.run testAt boxR1011010 treeR1011010=true := by
  rw [treeR1011010,FourDim.run,Bool.and_eq_true]
  exact ⟨certR10110100,certR10110101⟩

def boxR1011011 : Region := ⟨⟨1,2,4⟩,⟨3,4,4⟩,⟨3,4,4⟩,⟨0,1,2⟩⟩
def treeR1011011 : Channel.Grid Route :=
  (.split .gap
    (.leaf .middleH)
    (.split .mass
      (.split .arm
        (.leaf .low)
        (.split .gap
          (.leaf .middleH)
          (.split .prob
            (.split .prob
              (.split .prob
                (.leaf .small)
                (.leaf .low))
              (.leaf .low))
            (.leaf .low))))
      (.leaf .low)))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1011011 : FourDim.run testAt boxR1011011 treeR1011011=true := by decide +kernel

def boxR101101 : Region := ⟨⟨1,2,4⟩,⟨3,4,4⟩,⟨1,2,2⟩,⟨0,1,2⟩⟩
def treeR101101 : Channel.Grid Route := .split .mass treeR1011010 treeR1011011
theorem certR101101 : FourDim.run testAt boxR101101 treeR101101=true := by
  rw [treeR101101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1011010,certR1011011⟩

def boxR10110 : Region := ⟨⟨1,2,4⟩,⟨1,2,2⟩,⟨1,2,2⟩,⟨0,1,2⟩⟩
def treeR10110 : Channel.Grid Route := .split .arm treeR101100 treeR101101
theorem certR10110 : FourDim.run testAt boxR10110 treeR10110=true := by
  rw [treeR10110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR101100,certR101101⟩

def boxR10111 : Region := ⟨⟨1,2,4⟩,⟨1,2,2⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩
def treeR10111 : Channel.Grid Route :=
  (.split .mass
    (.leaf .low)
    (.split .arm
      (.leaf .low)
      (.leaf .low)))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR10111 : FourDim.run testAt boxR10111 treeR10111=true := by decide +kernel

def boxR1011 : Region := ⟨⟨1,2,4⟩,⟨1,2,2⟩,⟨1,2,2⟩,⟨0,1,1⟩⟩
def treeR1011 : Channel.Grid Route := .split .gap treeR10110 treeR10111
theorem certR1011 : FourDim.run testAt boxR1011 treeR1011=true := by
  rw [treeR1011,FourDim.run,Bool.and_eq_true]
  exact ⟨certR10110,certR10111⟩

def boxR101 : Region := ⟨⟨1,2,4⟩,⟨0,1,1⟩,⟨1,2,2⟩,⟨0,1,1⟩⟩
def treeR101 : Channel.Grid Route := .split .arm treeR1010 treeR1011
theorem certR101 : FourDim.run testAt boxR101 treeR101=true := by
  rw [treeR101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1010,certR1011⟩

def boxR10 : Region := ⟨⟨0,1,2⟩,⟨0,1,1⟩,⟨1,2,2⟩,⟨0,1,1⟩⟩
def treeR10 : Channel.Grid Route := .split .prob treeR100 treeR101
theorem certR10 : FourDim.run testAt boxR10 treeR10=true := by
  rw [treeR10,FourDim.run,Bool.and_eq_true]
  exact ⟨certR100,certR101⟩

def boxR1100 : Region := ⟨⟨1,2,2⟩,⟨0,1,2⟩,⟨1,2,2⟩,⟨0,1,2⟩⟩
def treeR1100 : Channel.Grid Route :=
  (.leaf .half)
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1100 : FourDim.run testAt boxR1100 treeR1100=true := by decide +kernel

def boxR1101 : Region := ⟨⟨1,2,2⟩,⟨0,1,2⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩
def treeR1101 : Channel.Grid Route :=
  (.split .arm
    (.leaf .half)
    (.split .mass
      (.leaf .half)
      (.split .arm
        (.leaf .half)
        (.split .prob
          (.split .prob
            (.leaf .low)
            (.split .gap
              (.leaf .half)
              (.split .mass
                (.leaf .half)
                (.split .gap
                  (.split .prob
                    (.leaf .low)
                    (.leaf .half))
                  (.leaf .low)))))
          (.split .gap
            (.leaf .half)
            (.split .prob
              (.split .mass
                (.leaf .half)
                (.split .gap
                  (.leaf .half)
                  (.split .prob
                    (.split .prob
                      (.leaf .low)
                      (.leaf .half))
                    (.leaf .half))))
              (.leaf .half)))))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1101 : FourDim.run testAt boxR1101 treeR1101=true := by decide +kernel

def boxR110 : Region := ⟨⟨1,2,2⟩,⟨0,1,2⟩,⟨1,2,2⟩,⟨0,1,1⟩⟩
def treeR110 : Channel.Grid Route := .split .gap treeR1100 treeR1101
theorem certR110 : FourDim.run testAt boxR110 treeR110=true := by
  rw [treeR110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1100,certR1101⟩

def boxR11100 : Region := ⟨⟨1,2,2⟩,⟨1,2,2⟩,⟨1,2,2⟩,⟨0,1,4⟩⟩
def treeR11100 : Channel.Grid Route :=
  (.leaf .none)
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR11100 : FourDim.run testAt boxR11100 treeR11100=true := by decide +kernel

def boxR11101000 : Region := ⟨⟨2,3,4⟩,⟨2,3,4⟩,⟨2,3,4⟩,⟨1,2,4⟩⟩
def treeR11101000 : Channel.Grid Route :=
  (.split .prob
    (.leaf .low)
    (.split .arm
      (.leaf .half)
      (.split .mass
        (.leaf .half)
        (.split .gap
          (.leaf .none)
          (.split .prob
            (.leaf .low)
            (.split .arm
              (.leaf .half)
              (.split .mass
                (.leaf .half)
                (.split .gap
                  (.leaf .none)
                  (.leaf .low)))))))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR11101000 : FourDim.run testAt boxR11101000 treeR11101000=true := by decide +kernel

def boxR11101001 : Region := ⟨⟨2,3,4⟩,⟨2,3,4⟩,⟨3,4,4⟩,⟨1,2,4⟩⟩
def treeR11101001 : Channel.Grid Route :=
  (.split .gap
    (.leaf .none)
    (.split .prob
      (.split .prob
        (.leaf .low)
        (.split .arm
          (.split .mass
            (.leaf .low)
            (.split .arm
              (.leaf .half)
              (.split .prob
                (.leaf .low)
                (.leaf .none))))
          (.split .mass
            (.leaf .low)
            (.leaf .low))))
      (.split .mass
        (.split .arm
          (.leaf .half)
          (.split .prob
            (.split .mass
              (.split .gap
                (.leaf .none)
                (.leaf .low))
              (.leaf .none))
            (.leaf .none)))
        (.leaf .none))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR11101001 : FourDim.run testAt boxR11101001 treeR11101001=true := by decide +kernel

def boxR1110100 : Region := ⟨⟨2,3,4⟩,⟨2,3,4⟩,⟨1,2,2⟩,⟨1,2,4⟩⟩
def treeR1110100 : Channel.Grid Route := .split .mass treeR11101000 treeR11101001
theorem certR1110100 : FourDim.run testAt boxR1110100 treeR1110100=true := by
  rw [treeR1110100,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11101000,certR11101001⟩

def boxR1110101 : Region := ⟨⟨2,3,4⟩,⟨3,4,4⟩,⟨1,2,2⟩,⟨1,2,4⟩⟩
def treeR1110101 : Channel.Grid Route :=
  (.split .mass
    (.split .mass
      (.leaf .low)
      (.split .gap
        (.leaf .middleH)
        (.split .prob
          (.leaf .low)
          (.split .arm
            (.split .prob
              (.leaf .low)
              (.split .mass
                (.leaf .low)
                (.split .gap
                  (.leaf .none)
                  (.leaf .low))))
            (.leaf .low)))))
    (.split .gap
      (.leaf .none)
      (.split .prob
        (.leaf .low)
        (.split .arm
          (.split .mass
            (.split .prob
              (.leaf .low)
              (.leaf .none))
            (.leaf .low))
          (.leaf .low)))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1110101 : FourDim.run testAt boxR1110101 treeR1110101=true := by decide +kernel

def boxR111010 : Region := ⟨⟨2,3,4⟩,⟨1,2,2⟩,⟨1,2,2⟩,⟨1,2,4⟩⟩
def treeR111010 : Channel.Grid Route := .split .arm treeR1110100 treeR1110101
theorem certR111010 : FourDim.run testAt boxR111010 treeR111010=true := by
  rw [treeR111010,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1110100,certR1110101⟩

def boxR111011 : Region := ⟨⟨3,4,4⟩,⟨1,2,2⟩,⟨1,2,2⟩,⟨1,2,4⟩⟩
def treeR111011 : Channel.Grid Route :=
  (.split .mass
    (.split .gap
      (.leaf .none)
      (.split .arm
        (.split .prob
          (.split .arm
            (.leaf .half)
            (.split .mass
              (.leaf .half)
              (.split .mass
                (.leaf .half)
                (.leaf .none))))
          (.leaf .half))
        (.split .prob
          (.split .mass
            (.leaf .low)
            (.split .prob
              (.split .mass
                (.split .arm
                  (.leaf .low)
                  (.leaf .low))
                (.leaf .none))
              (.leaf .none)))
          (.split .mass
            (.split .gap
              (.leaf .none)
              (.leaf .low))
            (.leaf .none)))))
    (.leaf .none))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR111011 : FourDim.run testAt boxR111011 treeR111011=true := by decide +kernel

def boxR11101 : Region := ⟨⟨1,2,2⟩,⟨1,2,2⟩,⟨1,2,2⟩,⟨1,2,4⟩⟩
def treeR11101 : Channel.Grid Route := .split .prob treeR111010 treeR111011
theorem certR11101 : FourDim.run testAt boxR11101 treeR11101=true := by
  rw [treeR11101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111010,certR111011⟩

def boxR1110 : Region := ⟨⟨1,2,2⟩,⟨1,2,2⟩,⟨1,2,2⟩,⟨0,1,2⟩⟩
def treeR1110 : Channel.Grid Route := .split .gap treeR11100 treeR11101
theorem certR1110 : FourDim.run testAt boxR1110 treeR1110=true := by
  rw [treeR1110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11100,certR11101⟩

def boxR111100 : Region := ⟨⟨2,3,4⟩,⟨1,2,2⟩,⟨2,3,4⟩,⟨1,2,2⟩⟩
def treeR111100 : Channel.Grid Route :=
  (.leaf .low)
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR111100 : FourDim.run testAt boxR111100 treeR111100=true := by decide +kernel

def boxR11110100 : Region := ⟨⟨4,5,8⟩,⟨2,3,4⟩,⟨3,4,4⟩,⟨1,2,2⟩⟩
def treeR11110100 : Channel.Grid Route :=
  (.leaf .low)
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR11110100 : FourDim.run testAt boxR11110100 treeR11110100=true := by decide +kernel

def boxR11110101000 : Region := ⟨⟨5,6,8⟩,⟨4,5,8⟩,⟨6,7,8⟩,⟨2,3,4⟩⟩
def treeR11110101000 : Channel.Grid Route :=
  (.split .gap
    (.split .prob
      (.leaf .low)
      (.leaf .half))
    (.leaf .low))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR11110101000 : FourDim.run testAt boxR11110101000 treeR11110101000=true := by decide +kernel

def boxR11110101001 : Region := ⟨⟨5,6,8⟩,⟨4,5,8⟩,⟨7,8,8⟩,⟨2,3,4⟩⟩
def treeR11110101001 : Channel.Grid Route :=
  (.split .gap
    (.split .prob
      (.split .arm
        (.leaf .half)
        (.split .gap
          (.split .prob
            (.leaf .low)
            (.leaf .half))
          (.leaf .low)))
      (.leaf .half))
    (.split .prob
      (.split .arm
        (.leaf .low)
        (.leaf .low))
      (.split .arm
        (.leaf .half)
        (.split .mass
          (.split .gap
            (.split .prob
              (.leaf .low)
              (.leaf .half))
            (.leaf .low))
          (.split .gap
            (.leaf .half)
            (.split .prob
              (.leaf .low)
              (.leaf .half)))))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR11110101001 : FourDim.run testAt boxR11110101001 treeR11110101001=true := by decide +kernel

def boxR1111010100 : Region := ⟨⟨5,6,8⟩,⟨4,5,8⟩,⟨3,4,4⟩,⟨2,3,4⟩⟩
def treeR1111010100 : Channel.Grid Route := .split .mass treeR11110101000 treeR11110101001
theorem certR1111010100 : FourDim.run testAt boxR1111010100 treeR1111010100=true := by
  rw [treeR1111010100,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11110101000,certR11110101001⟩

def boxR1111010101 : Region := ⟨⟨5,6,8⟩,⟨5,6,8⟩,⟨3,4,4⟩,⟨2,3,4⟩⟩
def treeR1111010101 : Channel.Grid Route :=
  (.split .gap
    (.split .prob
      (.leaf .low)
      (.split .mass
        (.split .mass
          (.leaf .low)
          (.split .arm
            (.split .gap
              (.split .prob
                (.split .prob
                  (.leaf .low)
                  (.leaf .none))
                (.leaf .none))
              (.split .prob
                (.leaf .low)
                (.split .arm
                  (.leaf .half)
                  (.leaf .low))))
            (.split .mass
              (.leaf .low)
              (.leaf .low))))
        (.split .arm
          (.split .mass
            (.split .gap
              (.leaf .none)
              (.split .prob
                (.leaf .low)
                (.leaf .none)))
            (.leaf .half))
          (.leaf .low))))
    (.leaf .low))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1111010101 : FourDim.run testAt boxR1111010101 treeR1111010101=true := by decide +kernel

def boxR111101010 : Region := ⟨⟨5,6,8⟩,⟨2,3,4⟩,⟨3,4,4⟩,⟨2,3,4⟩⟩
def treeR111101010 : Channel.Grid Route := .split .arm treeR1111010100 treeR1111010101
theorem certR111101010 : FourDim.run testAt boxR111101010 treeR111101010=true := by
  rw [treeR111101010,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111010100,certR1111010101⟩

def boxR111101011 : Region := ⟨⟨5,6,8⟩,⟨2,3,4⟩,⟨3,4,4⟩,⟨3,4,4⟩⟩
def treeR111101011 : Channel.Grid Route :=
  (.split .arm
    (.split .mass
      (.leaf .low)
      (.split .gap
        (.split .prob
          (.leaf .low)
          (.split .arm
            (.split .mass
              (.leaf .low)
              (.split .gap
                (.split .prob
                  (.leaf .low)
                  (.leaf .half))
                (.leaf .low)))
            (.leaf .low)))
        (.leaf .low)))
    (.leaf .low))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR111101011 : FourDim.run testAt boxR111101011 treeR111101011=true := by decide +kernel

def boxR11110101 : Region := ⟨⟨5,6,8⟩,⟨2,3,4⟩,⟨3,4,4⟩,⟨1,2,2⟩⟩
def treeR11110101 : Channel.Grid Route := .split .gap treeR111101010 treeR111101011
theorem certR11110101 : FourDim.run testAt boxR11110101 treeR11110101=true := by
  rw [treeR11110101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111101010,certR111101011⟩

def boxR1111010 : Region := ⟨⟨2,3,4⟩,⟨2,3,4⟩,⟨3,4,4⟩,⟨1,2,2⟩⟩
def treeR1111010 : Channel.Grid Route := .split .prob treeR11110100 treeR11110101
theorem certR1111010 : FourDim.run testAt boxR1111010 treeR1111010=true := by
  rw [treeR1111010,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11110100,certR11110101⟩

def boxR1111011 : Region := ⟨⟨2,3,4⟩,⟨3,4,4⟩,⟨3,4,4⟩,⟨1,2,2⟩⟩
def treeR1111011 : Channel.Grid Route :=
  (.leaf .low)
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1111011 : FourDim.run testAt boxR1111011 treeR1111011=true := by decide +kernel

def boxR111101 : Region := ⟨⟨2,3,4⟩,⟨1,2,2⟩,⟨3,4,4⟩,⟨1,2,2⟩⟩
def treeR111101 : Channel.Grid Route := .split .arm treeR1111010 treeR1111011
theorem certR111101 : FourDim.run testAt boxR111101 treeR111101=true := by
  rw [treeR111101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111010,certR1111011⟩

def boxR11110 : Region := ⟨⟨2,3,4⟩,⟨1,2,2⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩
def treeR11110 : Channel.Grid Route := .split .mass treeR111100 treeR111101
theorem certR11110 : FourDim.run testAt boxR11110 treeR11110=true := by
  rw [treeR11110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111100,certR111101⟩

def boxR1111100 : Region := ⟨⟨3,4,4⟩,⟨2,3,4⟩,⟨2,3,4⟩,⟨1,2,2⟩⟩
def treeR1111100 : Channel.Grid Route :=
  (.split .arm
    (.leaf .half)
    (.split .mass
      (.leaf .half)
      (.split .gap
        (.split .prob
          (.split .gap
            (.split .prob
              (.leaf .low)
              (.leaf .half))
            (.leaf .low))
          (.leaf .half))
        (.split .prob
          (.leaf .low)
          (.split .gap
            (.split .prob
              (.leaf .low)
              (.leaf .half))
            (.leaf .low))))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1111100 : FourDim.run testAt boxR1111100 treeR1111100=true := by decide +kernel

def boxR1111101000 : Region := ⟨⟨6,7,8⟩,⟨4,5,8⟩,⟨3,4,4⟩,⟨2,3,4⟩⟩
def treeR1111101000 : Channel.Grid Route :=
  (.split .mass
    (.leaf .half)
    (.leaf .half))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1111101000 : FourDim.run testAt boxR1111101000 treeR1111101000=true := by decide +kernel

def boxR1111101001000 : Region := ⟨⟨6,7,8⟩,⟨5,6,8⟩,⟨6,7,8⟩,⟨8,9,16⟩⟩
def treeR1111101001000 : Channel.Grid Route :=
  (.leaf .none)
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1111101001000 : FourDim.run testAt boxR1111101001000 treeR1111101001000=true := by decide +kernel

def boxR1111101001001 : Region := ⟨⟨6,7,8⟩,⟨5,6,8⟩,⟨6,7,8⟩,⟨9,10,16⟩⟩
def treeR1111101001001 : Channel.Grid Route :=
  (.split .prob
    (.split .arm
      (.split .mass
        (.leaf .half)
        (.split .prob
          (.split .arm
            (.leaf .half)
            (.split .prob
              (.leaf .low)
              (.leaf .half)))
          (.leaf .half)))
      (.split .prob
        (.leaf .low)
        (.split .mass
          (.split .arm
            (.split .prob
              (.leaf .low)
              (.leaf .half))
            (.leaf .low))
          (.leaf .none))))
    (.split .arm
      (.leaf .half)
      (.split .mass
        (.split .prob
          (.split .arm
            (.leaf .half)
            (.split .gap
              (.leaf .none)
              (.leaf .low)))
          (.leaf .half))
        (.leaf .half))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1111101001001 : FourDim.run testAt boxR1111101001001 treeR1111101001001=true := by decide +kernel

def boxR111110100100 : Region := ⟨⟨6,7,8⟩,⟨5,6,8⟩,⟨6,7,8⟩,⟨4,5,8⟩⟩
def treeR111110100100 : Channel.Grid Route := .split .gap treeR1111101001000 treeR1111101001001
theorem certR111110100100 : FourDim.run testAt boxR111110100100 treeR111110100100=true := by
  rw [treeR111110100100,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111101001000,certR1111101001001⟩

def boxR111110100101 : Region := ⟨⟨6,7,8⟩,⟨5,6,8⟩,⟨6,7,8⟩,⟨5,6,8⟩⟩
def treeR111110100101 : Channel.Grid Route :=
  (.split .prob
    (.split .arm
      (.split .mass
        (.leaf .low)
        (.split .gap
          (.split .prob
            (.leaf .low)
            (.leaf .half))
          (.leaf .low)))
      (.leaf .low))
    (.split .arm
      (.leaf .half)
      (.split .gap
        (.split .prob
          (.split .mass
            (.leaf .low)
            (.split .prob
              (.leaf .low)
              (.leaf .half)))
          (.leaf .half))
        (.leaf .low))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR111110100101 : FourDim.run testAt boxR111110100101 treeR111110100101=true := by decide +kernel

def boxR11111010010 : Region := ⟨⟨6,7,8⟩,⟨5,6,8⟩,⟨6,7,8⟩,⟨2,3,4⟩⟩
def treeR11111010010 : Channel.Grid Route := .split .gap treeR111110100100 treeR111110100101
theorem certR11111010010 : FourDim.run testAt boxR11111010010 treeR11111010010=true := by
  rw [treeR11111010010,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111110100100,certR111110100101⟩

def boxR11111010011 : Region := ⟨⟨6,7,8⟩,⟨5,6,8⟩,⟨7,8,8⟩,⟨2,3,4⟩⟩
def treeR11111010011 : Channel.Grid Route :=
  (.split .gap
    (.leaf .half)
    (.split .prob
      (.split .arm
        (.split .mass
          (.split .gap
            (.leaf .half)
            (.split .prob
              (.leaf .low)
              (.leaf .half)))
          (.leaf .half))
        (.leaf .low))
      (.leaf .half)))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR11111010011 : FourDim.run testAt boxR11111010011 treeR11111010011=true := by decide +kernel

def boxR1111101001 : Region := ⟨⟨6,7,8⟩,⟨5,6,8⟩,⟨3,4,4⟩,⟨2,3,4⟩⟩
def treeR1111101001 : Channel.Grid Route := .split .mass treeR11111010010 treeR11111010011
theorem certR1111101001 : FourDim.run testAt boxR1111101001 treeR1111101001=true := by
  rw [treeR1111101001,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11111010010,certR11111010011⟩

def boxR111110100 : Region := ⟨⟨6,7,8⟩,⟨2,3,4⟩,⟨3,4,4⟩,⟨2,3,4⟩⟩
def treeR111110100 : Channel.Grid Route := .split .arm treeR1111101000 treeR1111101001
theorem certR111110100 : FourDim.run testAt boxR111110100 treeR111110100=true := by
  rw [treeR111110100,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111101000,certR1111101001⟩

def boxR111110101 : Region := ⟨⟨7,8,8⟩,⟨2,3,4⟩,⟨3,4,4⟩,⟨2,3,4⟩⟩
def treeR111110101 : Channel.Grid Route :=
  (.leaf .half)
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR111110101 : FourDim.run testAt boxR111110101 treeR111110101=true := by decide +kernel

def boxR11111010 : Region := ⟨⟨3,4,4⟩,⟨2,3,4⟩,⟨3,4,4⟩,⟨2,3,4⟩⟩
def treeR11111010 : Channel.Grid Route := .split .prob treeR111110100 treeR111110101
theorem certR11111010 : FourDim.run testAt boxR11111010 treeR11111010=true := by
  rw [treeR11111010,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111110100,certR111110101⟩

def boxR11111011000 : Region := ⟨⟨6,7,8⟩,⟨4,5,8⟩,⟨6,7,8⟩,⟨3,4,4⟩⟩
def treeR11111011000 : Channel.Grid Route :=
  (.split .gap
    (.split .prob
      (.leaf .low)
      (.leaf .half))
    (.leaf .low))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR11111011000 : FourDim.run testAt boxR11111011000 treeR11111011000=true := by decide +kernel

def boxR111110110010 : Region := ⟨⟨6,7,8⟩,⟨4,5,8⟩,⟨7,8,8⟩,⟨6,7,8⟩⟩
def treeR111110110010 : Channel.Grid Route :=
  (.split .prob
    (.split .arm
      (.split .mass
        (.leaf .half)
        (.leaf .half))
      (.split .mass
        (.split .gap
          (.split .prob
            (.leaf .low)
            (.leaf .half))
          (.leaf .low))
        (.split .gap
          (.leaf .half)
          (.split .prob
            (.leaf .low)
            (.leaf .half)))))
    (.leaf .half))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR111110110010 : FourDim.run testAt boxR111110110010 treeR111110110010=true := by decide +kernel

def boxR1111101100110 : Region := ⟨⟨12,13,16⟩,⟨4,5,8⟩,⟨7,8,8⟩,⟨7,8,8⟩⟩
def treeR1111101100110 : Channel.Grid Route :=
  (.split .arm
    (.split .mass
      (.leaf .low)
      (.split .prob
        (.leaf .low)
        (.split .gap
          (.split .arm
            (.leaf .half)
            (.split .prob
              (.leaf .low)
              (.leaf .half)))
          (.split .arm
            (.split .prob
              (.leaf .low)
              (.leaf .half))
            (.leaf .low)))))
    (.leaf .low))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1111101100110 : FourDim.run testAt boxR1111101100110 treeR1111101100110=true := by decide +kernel

def boxR1111101100111 : Region := ⟨⟨13,14,16⟩,⟨4,5,8⟩,⟨7,8,8⟩,⟨7,8,8⟩⟩
def treeR1111101100111 : Channel.Grid Route :=
  (.split .arm
    (.split .gap
      (.leaf .half)
      (.split .prob
        (.split .mass
          (.leaf .low)
          (.split .arm
            (.leaf .half)
            (.split .mass
              (.split .prob
                (.leaf .low)
                (.leaf .half))
              (.leaf .half))))
        (.leaf .half)))
    (.split .mass
      (.split .gap
        (.split .prob
          (.leaf .low)
          (.leaf .half))
        (.leaf .low))
      (.split .gap
        (.leaf .half)
        (.split .prob
          (.leaf .low)
          (.leaf .half)))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1111101100111 : FourDim.run testAt boxR1111101100111 treeR1111101100111=true := by decide +kernel

def boxR111110110011 : Region := ⟨⟨6,7,8⟩,⟨4,5,8⟩,⟨7,8,8⟩,⟨7,8,8⟩⟩
def treeR111110110011 : Channel.Grid Route := .split .prob treeR1111101100110 treeR1111101100111
theorem certR111110110011 : FourDim.run testAt boxR111110110011 treeR111110110011=true := by
  rw [treeR111110110011,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111101100110,certR1111101100111⟩

def boxR11111011001 : Region := ⟨⟨6,7,8⟩,⟨4,5,8⟩,⟨7,8,8⟩,⟨3,4,4⟩⟩
def treeR11111011001 : Channel.Grid Route := .split .gap treeR111110110010 treeR111110110011
theorem certR11111011001 : FourDim.run testAt boxR11111011001 treeR11111011001=true := by
  rw [treeR11111011001,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111110110010,certR111110110011⟩

def boxR1111101100 : Region := ⟨⟨6,7,8⟩,⟨4,5,8⟩,⟨3,4,4⟩,⟨3,4,4⟩⟩
def treeR1111101100 : Channel.Grid Route := .split .mass treeR11111011000 treeR11111011001
theorem certR1111101100 : FourDim.run testAt boxR1111101100 treeR1111101100=true := by
  rw [treeR1111101100,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11111011000,certR11111011001⟩

def boxR1111101101 : Region := ⟨⟨6,7,8⟩,⟨5,6,8⟩,⟨3,4,4⟩,⟨3,4,4⟩⟩
def treeR1111101101 : Channel.Grid Route :=
  (.split .gap
    (.split .prob
      (.leaf .low)
      (.split .arm
        (.split .mass
          (.split .mass
            (.leaf .low)
            (.split .gap
              (.split .prob
                (.leaf .low)
                (.leaf .half))
              (.leaf .low)))
          (.split .prob
            (.leaf .low)
            (.leaf .half)))
        (.leaf .low)))
    (.leaf .low))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1111101101 : FourDim.run testAt boxR1111101101 treeR1111101101=true := by decide +kernel

def boxR111110110 : Region := ⟨⟨6,7,8⟩,⟨2,3,4⟩,⟨3,4,4⟩,⟨3,4,4⟩⟩
def treeR111110110 : Channel.Grid Route := .split .arm treeR1111101100 treeR1111101101
theorem certR111110110 : FourDim.run testAt boxR111110110 treeR111110110=true := by
  rw [treeR111110110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111101100,certR1111101101⟩

def boxR1111101110 : Region := ⟨⟨7,8,8⟩,⟨4,5,8⟩,⟨3,4,4⟩,⟨3,4,4⟩⟩
def treeR1111101110 : Channel.Grid Route :=
  (.split .mass
    (.split .mass
      (.leaf .half)
      (.leaf .half))
    (.leaf .half))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1111101110 : FourDim.run testAt boxR1111101110 treeR1111101110=true := by decide +kernel

def boxR1111101111 : Region := ⟨⟨7,8,8⟩,⟨5,6,8⟩,⟨3,4,4⟩,⟨3,4,4⟩⟩
def treeR1111101111 : Channel.Grid Route :=
  (.split .mass
    (.split .gap
      (.split .prob
        (.split .arm
          (.leaf .half)
          (.split .prob
            (.leaf .low)
            (.leaf .half)))
        (.leaf .half))
      (.split .prob
        (.split .arm
          (.split .mass
            (.leaf .low)
            (.split .gap
              (.split .prob
                (.leaf .low)
                (.leaf .half))
              (.leaf .low)))
          (.leaf .low))
        (.split .arm
          (.leaf .half)
          (.split .prob
            (.leaf .low)
            (.leaf .half)))))
    (.split .arm
      (.leaf .half)
      (.leaf .half)))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1111101111 : FourDim.run testAt boxR1111101111 treeR1111101111=true := by decide +kernel

def boxR111110111 : Region := ⟨⟨7,8,8⟩,⟨2,3,4⟩,⟨3,4,4⟩,⟨3,4,4⟩⟩
def treeR111110111 : Channel.Grid Route := .split .arm treeR1111101110 treeR1111101111
theorem certR111110111 : FourDim.run testAt boxR111110111 treeR111110111=true := by
  rw [treeR111110111,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111101110,certR1111101111⟩

def boxR11111011 : Region := ⟨⟨3,4,4⟩,⟨2,3,4⟩,⟨3,4,4⟩,⟨3,4,4⟩⟩
def treeR11111011 : Channel.Grid Route := .split .prob treeR111110110 treeR111110111
theorem certR11111011 : FourDim.run testAt boxR11111011 treeR11111011=true := by
  rw [treeR11111011,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111110110,certR111110111⟩

def boxR1111101 : Region := ⟨⟨3,4,4⟩,⟨2,3,4⟩,⟨3,4,4⟩,⟨1,2,2⟩⟩
def treeR1111101 : Channel.Grid Route := .split .gap treeR11111010 treeR11111011
theorem certR1111101 : FourDim.run testAt boxR1111101 treeR1111101=true := by
  rw [treeR1111101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11111010,certR11111011⟩

def boxR111110 : Region := ⟨⟨3,4,4⟩,⟨2,3,4⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩
def treeR111110 : Channel.Grid Route := .split .mass treeR1111100 treeR1111101
theorem certR111110 : FourDim.run testAt boxR111110 treeR111110=true := by
  rw [treeR111110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111100,certR1111101⟩

def boxR11111100 : Region := ⟨⟨3,4,4⟩,⟨3,4,4⟩,⟨4,5,8⟩,⟨1,2,2⟩⟩
def treeR11111100 : Channel.Grid Route :=
  (.leaf .low)
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR11111100 : FourDim.run testAt boxR11111100 treeR11111100=true := by decide +kernel

def boxR1111110100 : Region := ⟨⟨6,7,8⟩,⟨3,4,4⟩,⟨5,6,8⟩,⟨2,3,4⟩⟩
def treeR1111110100 : Channel.Grid Route :=
  (.split .arm
    (.split .gap
      (.split .prob
        (.leaf .low)
        (.split .mass
          (.leaf .low)
          (.split .gap
            (.split .prob
              (.split .prob
                (.leaf .low)
                (.leaf .none))
              (.leaf .none))
            (.leaf .low))))
      (.leaf .low))
    (.leaf .low))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1111110100 : FourDim.run testAt boxR1111110100 treeR1111110100=true := by decide +kernel

def boxR1111110101000 : Region := ⟨⟨14,15,16⟩,⟨6,7,8⟩,⟨5,6,8⟩,⟨4,5,8⟩⟩
def treeR1111110101000 : Channel.Grid Route :=
  (.split .arm
    (.split .mass
      (.leaf .half)
      (.split .gap
        (.leaf .none)
        (.split .prob
          (.split .mass
            (.leaf .low)
            (.leaf .none))
          (.leaf .half))))
    (.split .mass
      (.split .gap
        (.split .prob
          (.leaf .low)
          (.leaf .none))
        (.leaf .low))
      (.split .gap
        (.leaf .none)
        (.split .gap
          (.leaf .none)
          (.leaf .low)))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1111110101000 : FourDim.run testAt boxR1111110101000 treeR1111110101000=true := by decide +kernel

def boxR1111110101001 : Region := ⟨⟨15,16,16⟩,⟨6,7,8⟩,⟨5,6,8⟩,⟨4,5,8⟩⟩
def treeR1111110101001 : Channel.Grid Route :=
  (.split .arm
    (.leaf .half)
    (.split .mass
      (.split .gap
        (.leaf .none)
        (.split .prob
          (.leaf .low)
          (.split .mass
            (.leaf .half)
            (.leaf .none))))
      (.leaf .none)))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR1111110101001 : FourDim.run testAt boxR1111110101001 treeR1111110101001=true := by decide +kernel

def boxR111111010100 : Region := ⟨⟨7,8,8⟩,⟨6,7,8⟩,⟨5,6,8⟩,⟨4,5,8⟩⟩
def treeR111111010100 : Channel.Grid Route := .split .prob treeR1111110101000 treeR1111110101001
theorem certR111111010100 : FourDim.run testAt boxR111111010100 treeR111111010100=true := by
  rw [treeR111111010100,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111110101000,certR1111110101001⟩

def boxR111111010101 : Region := ⟨⟨7,8,8⟩,⟨6,7,8⟩,⟨5,6,8⟩,⟨5,6,8⟩⟩
def treeR111111010101 : Channel.Grid Route :=
  (.split .mass
    (.leaf .low)
    (.split .prob
      (.split .arm
        (.split .gap
          (.split .prob
            (.leaf .low)
            (.leaf .half))
          (.leaf .low))
        (.leaf .low))
      (.split .arm
        (.leaf .half)
        (.split .prob
          (.leaf .low)
          (.leaf .half)))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR111111010101 : FourDim.run testAt boxR111111010101 treeR111111010101=true := by decide +kernel

def boxR11111101010 : Region := ⟨⟨7,8,8⟩,⟨6,7,8⟩,⟨5,6,8⟩,⟨2,3,4⟩⟩
def treeR11111101010 : Channel.Grid Route := .split .gap treeR111111010100 treeR111111010101
theorem certR11111101010 : FourDim.run testAt boxR11111101010 treeR11111101010=true := by
  rw [treeR11111101010,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111111010100,certR111111010101⟩

def boxR11111101011 : Region := ⟨⟨7,8,8⟩,⟨7,8,8⟩,⟨5,6,8⟩,⟨2,3,4⟩⟩
def treeR11111101011 : Channel.Grid Route :=
  (.split .gap
    (.split .prob
      (.leaf .low)
      (.split .gap
        (.leaf .none)
        (.leaf .low)))
    (.leaf .low))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR11111101011 : FourDim.run testAt boxR11111101011 treeR11111101011=true := by decide +kernel

def boxR1111110101 : Region := ⟨⟨7,8,8⟩,⟨3,4,4⟩,⟨5,6,8⟩,⟨2,3,4⟩⟩
def treeR1111110101 : Channel.Grid Route := .split .arm treeR11111101010 treeR11111101011
theorem certR1111110101 : FourDim.run testAt boxR1111110101 treeR1111110101=true := by
  rw [treeR1111110101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11111101010,certR11111101011⟩

def boxR111111010 : Region := ⟨⟨3,4,4⟩,⟨3,4,4⟩,⟨5,6,8⟩,⟨2,3,4⟩⟩
def treeR111111010 : Channel.Grid Route := .split .prob treeR1111110100 treeR1111110101
theorem certR111111010 : FourDim.run testAt boxR111111010 treeR111111010=true := by
  rw [treeR111111010,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111110100,certR1111110101⟩

def boxR111111011 : Region := ⟨⟨3,4,4⟩,⟨3,4,4⟩,⟨5,6,8⟩,⟨3,4,4⟩⟩
def treeR111111011 : Channel.Grid Route :=
  (.split .prob
    (.leaf .low)
    (.split .arm
      (.leaf .low)
      (.split .gap
        (.leaf .low)
        (.leaf .tangent))))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR111111011 : FourDim.run testAt boxR111111011 treeR111111011=true := by decide +kernel

def boxR11111101 : Region := ⟨⟨3,4,4⟩,⟨3,4,4⟩,⟨5,6,8⟩,⟨1,2,2⟩⟩
def treeR11111101 : Channel.Grid Route := .split .gap treeR111111010 treeR111111011
theorem certR11111101 : FourDim.run testAt boxR11111101 treeR11111101=true := by
  rw [treeR11111101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111111010,certR111111011⟩

def boxR1111110 : Region := ⟨⟨3,4,4⟩,⟨3,4,4⟩,⟨2,3,4⟩,⟨1,2,2⟩⟩
def treeR1111110 : Channel.Grid Route := .split .mass treeR11111100 treeR11111101
theorem certR1111110 : FourDim.run testAt boxR1111110 treeR1111110=true := by
  rw [treeR1111110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11111100,certR11111101⟩

def boxR11111110 : Region := ⟨⟨3,4,4⟩,⟨3,4,4⟩,⟨3,4,4⟩,⟨2,3,4⟩⟩
def treeR11111110 : Channel.Grid Route :=
  (.split .prob
    (.split .gap
      (.split .mass
        (.split .arm
          (.split .gap
            (.leaf .none)
            (.split .prob
              (.leaf .low)
              (.split .prob
                (.leaf .low)
                (.leaf .none))))
          (.leaf .low))
        (.leaf .half))
      (.leaf .low))
    (.split .mass
      (.split .gap
        (.leaf .none)
        (.split .arm
          (.split .prob
            (.split .arm
              (.split .mass
                (.split .gap
                  (.split .arm
                    (.leaf .half)
                    (.leaf .low))
                  (.leaf .low))
                (.leaf .half))
              (.leaf .low))
            (.leaf .half))
          (.leaf .low)))
      (.leaf .half)))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR11111110 : FourDim.run testAt boxR11111110 treeR11111110=true := by decide +kernel

def boxR11111111 : Region := ⟨⟨3,4,4⟩,⟨3,4,4⟩,⟨3,4,4⟩,⟨3,4,4⟩⟩
def treeR11111111 : Channel.Grid Route :=
  (.split .prob
    (.leaf .low)
    (.split .mass
      (.split .arm
        (.split .gap
          (.split .prob
            (.leaf .low)
            (.leaf .half))
          (.leaf .low))
        (.leaf .low))
      (.leaf .half)))
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4500 in
theorem certR11111111 : FourDim.run testAt boxR11111111 treeR11111111=true := by decide +kernel

def boxR1111111 : Region := ⟨⟨3,4,4⟩,⟨3,4,4⟩,⟨3,4,4⟩,⟨1,2,2⟩⟩
def treeR1111111 : Channel.Grid Route := .split .gap treeR11111110 treeR11111111
theorem certR1111111 : FourDim.run testAt boxR1111111 treeR1111111=true := by
  rw [treeR1111111,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11111110,certR11111111⟩

def boxR111111 : Region := ⟨⟨3,4,4⟩,⟨3,4,4⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩
def treeR111111 : Channel.Grid Route := .split .mass treeR1111110 treeR1111111
theorem certR111111 : FourDim.run testAt boxR111111 treeR111111=true := by
  rw [treeR111111,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111110,certR1111111⟩

def boxR11111 : Region := ⟨⟨3,4,4⟩,⟨1,2,2⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩
def treeR11111 : Channel.Grid Route := .split .arm treeR111110 treeR111111
theorem certR11111 : FourDim.run testAt boxR11111 treeR11111=true := by
  rw [treeR11111,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111110,certR111111⟩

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

def boxR11 : Region := ⟨⟨1,2,2⟩,⟨0,1,1⟩,⟨1,2,2⟩,⟨0,1,1⟩⟩
def treeR11 : Channel.Grid Route := .split .arm treeR110 treeR111
theorem certR11 : FourDim.run testAt boxR11 treeR11=true := by
  rw [treeR11,FourDim.run,Bool.and_eq_true]
  exact ⟨certR110,certR111⟩

def boxR1 : Region := ⟨⟨0,1,1⟩,⟨0,1,1⟩,⟨1,2,2⟩,⟨0,1,1⟩⟩
def treeR1 : Channel.Grid Route := .split .prob treeR10 treeR11
theorem certR1 : FourDim.run testAt boxR1 treeR1=true := by
  rw [treeR1,FourDim.run,Bool.and_eq_true]
  exact ⟨certR10,certR11⟩

def boxR : Region := ⟨⟨0,1,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩
def treeR : Channel.Grid Route := .split .mass treeR0 treeR1
theorem certR : FourDim.run testAt boxR treeR=true := by
  rw [treeR,FourDim.run,Bool.and_eq_true]
  exact ⟨certR0,certR1⟩


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.OneHigh
