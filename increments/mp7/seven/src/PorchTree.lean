import PorchTable
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
open Cubes

def treeR0 : Branch :=
  (.node .a)
def regionR0 : Region := ⟨⟨0,1,2⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR0 : verify regionR0 treeR0=true := by decide +kernel

def treeR10 : Branch :=
  (.node .a)
def regionR10 : Region := ⟨⟨1,2,2⟩,⟨0,1,1⟩,⟨0,1,2⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR10 : verify regionR10 treeR10=true := by decide +kernel

def treeR1100 : Branch :=
  (.node .a)
def regionR1100 : Region := ⟨⟨2,3,4⟩,⟨0,1,2⟩,⟨1,2,2⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR1100 : verify regionR1100 treeR1100=true := by decide +kernel

def treeR11010 : Branch :=
  (.node .a)
def regionR11010 : Region := ⟨⟨3,4,4⟩,⟨0,1,2⟩,⟨2,3,4⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR11010 : verify regionR11010 treeR11010=true := by decide +kernel

def treeR110110 : Branch :=
  (.node .d)
def regionR110110 : Region := ⟨⟨3,4,4⟩,⟨0,1,2⟩,⟨6,7,8⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR110110 : verify regionR110110 treeR110110=true := by decide +kernel

def treeR1101110 : Branch :=
  (.fork .prob
    (.node .a)
    (.fork .prob
      (.node .a)
      (.node .f)))
def regionR1101110 : Region := ⟨⟨3,4,4⟩,⟨0,1,4⟩,⟨7,8,8⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR1101110 : verify regionR1101110 treeR1101110=true := by decide +kernel

def treeR110111100 : Branch :=
  (.node .a)
def regionR110111100 : Region := ⟨⟨6,7,8⟩,⟨2,3,8⟩,⟨7,8,8⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR110111100 : verify regionR110111100 treeR110111100=true := by decide +kernel

def treeR1101111010 : Branch :=
  (.node .a)
def regionR1101111010 : Region := ⟨⟨12,13,16⟩,⟨3,4,8⟩,⟨7,8,8⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR1101111010 : verify regionR1101111010 treeR1101111010=true := by decide +kernel

def treeR11011110110 : Branch :=
  (.node .d)
def regionR11011110110 : Region := ⟨⟨13,14,16⟩,⟨3,4,8⟩,⟨14,15,16⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR11011110110 : verify regionR11011110110 treeR11011110110=true := by decide +kernel

def treeR110111101110 : Branch :=
  (.node .d)
def regionR110111101110 : Region := ⟨⟨13,14,16⟩,⟨3,4,8⟩,⟨30,31,32⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR110111101110 : verify regionR110111101110 treeR110111101110=true := by decide +kernel

def treeR1101111011110 : Branch :=
  (.node .e)
def regionR1101111011110 : Region := ⟨⟨26,27,32⟩,⟨3,4,8⟩,⟨31,32,32⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR1101111011110 : verify regionR1101111011110 treeR1101111011110=true := by decide +kernel

def treeR11011110111110 : Branch :=
  (.fork .arm
    (.node .f)
    (.fork .prob
      (.fork .mass
        (.node .a)
        (.node .f))
      (.node .f)))
def regionR11011110111110 : Region := ⟨⟨27,28,32⟩,⟨6,7,16⟩,⟨31,32,32⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR11011110111110 : verify regionR11011110111110 treeR11011110111110=true := by decide +kernel

def treeR11011110111111 : Branch :=
  (.fork .arm
    (.fork .mass
      (.fork .prob
        (.node .d)
        (.fork .prob
          (.node .e)
          (.node .f)))
      (.node .f))
    (.fork .prob
      (.fork .arm
        (.fork .mass
          (.node .e)
          (.fork .prob
            (.node .e)
            (.node .f)))
        (.node .e))
      (.fork .mass
        (.fork .arm
          (.fork .prob
            (.node .e)
            (.node .f))
          (.node .e))
        (.node .f))))
def regionR11011110111111 : Region := ⟨⟨27,28,32⟩,⟨7,8,16⟩,⟨31,32,32⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR11011110111111 : verify regionR11011110111111 treeR11011110111111=true := by decide +kernel

def treeR1101111011111 : Branch := .fork .arm treeR11011110111110 treeR11011110111111
def regionR1101111011111 : Region := ⟨⟨27,28,32⟩,⟨3,4,8⟩,⟨31,32,32⟩⟩
theorem certR1101111011111 : verify regionR1101111011111 treeR1101111011111=true :=
  by rw [treeR1101111011111,verify,Bool.and_eq_true];exact ⟨certR11011110111110,certR11011110111111⟩

def treeR110111101111 : Branch := .fork .prob treeR1101111011110 treeR1101111011111
def regionR110111101111 : Region := ⟨⟨13,14,16⟩,⟨3,4,8⟩,⟨31,32,32⟩⟩
theorem certR110111101111 : verify regionR110111101111 treeR110111101111=true :=
  by rw [treeR110111101111,verify,Bool.and_eq_true];exact ⟨certR1101111011110,certR1101111011111⟩

def treeR11011110111 : Branch := .fork .mass treeR110111101110 treeR110111101111
def regionR11011110111 : Region := ⟨⟨13,14,16⟩,⟨3,4,8⟩,⟨15,16,16⟩⟩
theorem certR11011110111 : verify regionR11011110111 treeR11011110111=true :=
  by rw [treeR11011110111,verify,Bool.and_eq_true];exact ⟨certR110111101110,certR110111101111⟩

def treeR1101111011 : Branch := .fork .mass treeR11011110110 treeR11011110111
def regionR1101111011 : Region := ⟨⟨13,14,16⟩,⟨3,4,8⟩,⟨7,8,8⟩⟩
theorem certR1101111011 : verify regionR1101111011 treeR1101111011=true :=
  by rw [treeR1101111011,verify,Bool.and_eq_true];exact ⟨certR11011110110,certR11011110111⟩

def treeR110111101 : Branch := .fork .prob treeR1101111010 treeR1101111011
def regionR110111101 : Region := ⟨⟨6,7,8⟩,⟨3,4,8⟩,⟨7,8,8⟩⟩
theorem certR110111101 : verify regionR110111101 treeR110111101=true :=
  by rw [treeR110111101,verify,Bool.and_eq_true];exact ⟨certR1101111010,certR1101111011⟩

def treeR11011110 : Branch := .fork .arm treeR110111100 treeR110111101
def regionR11011110 : Region := ⟨⟨6,7,8⟩,⟨1,2,4⟩,⟨7,8,8⟩⟩
theorem certR11011110 : verify regionR11011110 treeR11011110=true :=
  by rw [treeR11011110,verify,Bool.and_eq_true];exact ⟨certR110111100,certR110111101⟩

def treeR110111110 : Branch :=
  (.fork .mass
    (.fork .prob
      (.node .d)
      (.fork .prob
        (.node .d)
        (.node .f)))
    (.node .f))
def regionR110111110 : Region := ⟨⟨7,8,8⟩,⟨2,3,8⟩,⟨7,8,8⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR110111110 : verify regionR110111110 treeR110111110=true := by decide +kernel

def treeR11011111100 : Branch :=
  (.node .d)
def regionR11011111100 : Region := ⟨⟨14,15,16⟩,⟨3,4,8⟩,⟨14,15,16⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR11011111100 : verify regionR11011111100 treeR11011111100=true := by decide +kernel

def treeR110111111010 : Branch :=
  (.fork .arm
    (.fork .prob
      (.fork .mass
        (.node .d)
        (.node .f))
      (.node .f))
    (.fork .prob
      (.fork .mass
        (.node .d)
        (.fork .prob
          (.fork .prob
            (.node .e)
            (.fork .mass
              (.node .d)
              (.node .f)))
          (.node .f)))
      (.fork .arm
        (.node .f)
        (.fork .prob
          (.fork .arm
            (.node .f)
            (.fork .mass
              (.fork .mass
                (.node .d)
                (.node .f))
              (.node .f)))
          (.node .f)))))
def regionR110111111010 : Region := ⟨⟨14,15,16⟩,⟨3,4,8⟩,⟨30,31,32⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR110111111010 : verify regionR110111111010 treeR110111111010=true := by decide +kernel

def treeR110111111011 : Branch :=
  (.node .f)
def regionR110111111011 : Region := ⟨⟨14,15,16⟩,⟨3,4,8⟩,⟨31,32,32⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR110111111011 : verify regionR110111111011 treeR110111111011=true := by decide +kernel

def treeR11011111101 : Branch := .fork .mass treeR110111111010 treeR110111111011
def regionR11011111101 : Region := ⟨⟨14,15,16⟩,⟨3,4,8⟩,⟨15,16,16⟩⟩
theorem certR11011111101 : verify regionR11011111101 treeR11011111101=true :=
  by rw [treeR11011111101,verify,Bool.and_eq_true];exact ⟨certR110111111010,certR110111111011⟩

def treeR1101111110 : Branch := .fork .mass treeR11011111100 treeR11011111101
def regionR1101111110 : Region := ⟨⟨14,15,16⟩,⟨3,4,8⟩,⟨7,8,8⟩⟩
theorem certR1101111110 : verify regionR1101111110 treeR1101111110=true :=
  by rw [treeR1101111110,verify,Bool.and_eq_true];exact ⟨certR11011111100,certR11011111101⟩

def treeR1101111111 : Branch :=
  (.fork .mass
    (.fork .mass
      (.node .d)
      (.fork .arm
        (.node .f)
        (.fork .prob
          (.fork .mass
            (.node .d)
            (.node .f))
          (.node .f))))
    (.node .f))
def regionR1101111111 : Region := ⟨⟨15,16,16⟩,⟨3,4,8⟩,⟨7,8,8⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR1101111111 : verify regionR1101111111 treeR1101111111=true := by decide +kernel

def treeR110111111 : Branch := .fork .prob treeR1101111110 treeR1101111111
def regionR110111111 : Region := ⟨⟨7,8,8⟩,⟨3,4,8⟩,⟨7,8,8⟩⟩
theorem certR110111111 : verify regionR110111111 treeR110111111=true :=
  by rw [treeR110111111,verify,Bool.and_eq_true];exact ⟨certR1101111110,certR1101111111⟩

def treeR11011111 : Branch := .fork .arm treeR110111110 treeR110111111
def regionR11011111 : Region := ⟨⟨7,8,8⟩,⟨1,2,4⟩,⟨7,8,8⟩⟩
theorem certR11011111 : verify regionR11011111 treeR11011111=true :=
  by rw [treeR11011111,verify,Bool.and_eq_true];exact ⟨certR110111110,certR110111111⟩

def treeR1101111 : Branch := .fork .prob treeR11011110 treeR11011111
def regionR1101111 : Region := ⟨⟨3,4,4⟩,⟨1,2,4⟩,⟨7,8,8⟩⟩
theorem certR1101111 : verify regionR1101111 treeR1101111=true :=
  by rw [treeR1101111,verify,Bool.and_eq_true];exact ⟨certR11011110,certR11011111⟩

def treeR110111 : Branch := .fork .arm treeR1101110 treeR1101111
def regionR110111 : Region := ⟨⟨3,4,4⟩,⟨0,1,2⟩,⟨7,8,8⟩⟩
theorem certR110111 : verify regionR110111 treeR110111=true :=
  by rw [treeR110111,verify,Bool.and_eq_true];exact ⟨certR1101110,certR1101111⟩

def treeR11011 : Branch := .fork .mass treeR110110 treeR110111
def regionR11011 : Region := ⟨⟨3,4,4⟩,⟨0,1,2⟩,⟨3,4,4⟩⟩
theorem certR11011 : verify regionR11011 treeR11011=true :=
  by rw [treeR11011,verify,Bool.and_eq_true];exact ⟨certR110110,certR110111⟩

def treeR1101 : Branch := .fork .mass treeR11010 treeR11011
def regionR1101 : Region := ⟨⟨3,4,4⟩,⟨0,1,2⟩,⟨1,2,2⟩⟩
theorem certR1101 : verify regionR1101 treeR1101=true :=
  by rw [treeR1101,verify,Bool.and_eq_true];exact ⟨certR11010,certR11011⟩

def treeR110 : Branch := .fork .prob treeR1100 treeR1101
def regionR110 : Region := ⟨⟨1,2,2⟩,⟨0,1,2⟩,⟨1,2,2⟩⟩
theorem certR110 : verify regionR110 treeR110=true :=
  by rw [treeR110,verify,Bool.and_eq_true];exact ⟨certR1100,certR1101⟩

def treeR1110 : Branch :=
  (.fork .arm
    (.node .a)
    (.fork .mass
      (.node .a)
      (.fork .prob
        (.node .b)
        (.fork .arm
          (.node .a)
          (.fork .mass
            (.node .a)
            (.fork .prob
              (.fork .arm
                (.node .b)
                (.fork .mass
                  (.node .b)
                  (.fork .prob
                    (.fork .arm
                      (.node .b)
                      (.fork .mass
                        (.node .b)
                        (.fork .arm
                          (.node .b)
                          (.fork .mass
                            (.node .b)
                            (.node .near)))))
                    (.node .b))))
              (.node .b)))))))
def regionR1110 : Region := ⟨⟨2,3,4⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR1110 : verify regionR1110 treeR1110=true := by decide +kernel

def treeR111100 : Branch :=
  (.fork .arm
    (.node .c)
    (.node .c))
def regionR111100 : Region := ⟨⟨3,4,4⟩,⟨2,3,4⟩,⟨2,3,4⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR111100 : verify regionR111100 treeR111100=true := by decide +kernel

def treeR1111010 : Branch :=
  (.node .d)
def regionR1111010 : Region := ⟨⟨3,4,4⟩,⟨2,3,4⟩,⟨6,7,8⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR1111010 : verify regionR1111010 treeR1111010=true := by decide +kernel

def treeR111101100 : Branch :=
  (.node .d)
def regionR111101100 : Region := ⟨⟨6,7,8⟩,⟨2,3,4⟩,⟨14,15,16⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR111101100 : verify regionR111101100 treeR111101100=true := by decide +kernel

def treeR11110110100 : Branch :=
  (.fork .arm
    (.node .a)
    (.node .a))
def regionR11110110100 : Region := ⟨⟨12,13,16⟩,⟨4,5,8⟩,⟨15,16,16⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR11110110100 : verify regionR11110110100 treeR11110110100=true := by decide +kernel

def treeR111101101010 : Branch :=
  (.fork .prob
    (.fork .mass
      (.node .d)
      (.fork .mass
        (.node .d)
        (.node .e)))
    (.fork .arm
      (.fork .mass
        (.node .d)
        (.fork .prob
          (.node .e)
          (.fork .arm
            (.fork .mass
              (.node .e)
              (.node .f))
            (.node .e))))
      (.fork .mass
        (.node .d)
        (.node .e))))
def regionR111101101010 : Region := ⟨⟨13,14,16⟩,⟨8,9,16⟩,⟨15,16,16⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR111101101010 : verify regionR111101101010 treeR111101101010=true := by decide +kernel

def treeR1111011010110 : Branch :=
  (.node .d)
def regionR1111011010110 : Region := ⟨⟨13,14,16⟩,⟨9,10,16⟩,⟨30,31,32⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR1111011010110 : verify regionR1111011010110 treeR1111011010110=true := by decide +kernel

def treeR111101101011100 : Branch :=
  (.node .d)
def regionR111101101011100 : Region := ⟨⟨26,27,32⟩,⟨9,10,16⟩,⟨62,63,64⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR111101101011100 : verify regionR111101101011100 treeR111101101011100=true := by decide +kernel

def treeR1111011010111010 : Branch :=
  (.fork .prob
    (.fork .mass
      (.node .d)
      (.node .e))
    (.node .e))
def regionR1111011010111010 : Region := ⟨⟨26,27,32⟩,⟨18,19,32⟩,⟨63,64,64⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR1111011010111010 : verify regionR1111011010111010 treeR1111011010111010=true := by decide +kernel

def treeR1111011010111011 : Branch :=
  (.fork .prob
    (.fork .mass
      (.node .d)
      (.fork .arm
        (.fork .prob
          (.fork .mass
            (.node .d)
            (.node .e))
          (.node .e))
        (.fork .mass
          (.node .d)
          (.fork .prob
            (.fork .arm
              (.fork .prob
                (.node .a)
                (.node .e))
              (.node .a))
            (.node .e)))))
    (.fork .arm
      (.node .e)
      (.fork .mass
        (.node .d)
        (.node .e))))
def regionR1111011010111011 : Region := ⟨⟨26,27,32⟩,⟨19,20,32⟩,⟨63,64,64⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR1111011010111011 : verify regionR1111011010111011 treeR1111011010111011=true := by decide +kernel

def treeR111101101011101 : Branch := .fork .arm treeR1111011010111010 treeR1111011010111011
def regionR111101101011101 : Region := ⟨⟨26,27,32⟩,⟨9,10,16⟩,⟨63,64,64⟩⟩
theorem certR111101101011101 : verify regionR111101101011101 treeR111101101011101=true :=
  by rw [treeR111101101011101,verify,Bool.and_eq_true];exact ⟨certR1111011010111010,certR1111011010111011⟩

def treeR11110110101110 : Branch := .fork .mass treeR111101101011100 treeR111101101011101
def regionR11110110101110 : Region := ⟨⟨26,27,32⟩,⟨9,10,16⟩,⟨31,32,32⟩⟩
theorem certR11110110101110 : verify regionR11110110101110 treeR11110110101110=true :=
  by rw [treeR11110110101110,verify,Bool.and_eq_true];exact ⟨certR111101101011100,certR111101101011101⟩

def treeR11110110101111 : Branch :=
  (.fork .arm
    (.node .e)
    (.fork .mass
      (.node .d)
      (.node .e)))
def regionR11110110101111 : Region := ⟨⟨27,28,32⟩,⟨9,10,16⟩,⟨31,32,32⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR11110110101111 : verify regionR11110110101111 treeR11110110101111=true := by decide +kernel

def treeR1111011010111 : Branch := .fork .prob treeR11110110101110 treeR11110110101111
def regionR1111011010111 : Region := ⟨⟨13,14,16⟩,⟨9,10,16⟩,⟨31,32,32⟩⟩
theorem certR1111011010111 : verify regionR1111011010111 treeR1111011010111=true :=
  by rw [treeR1111011010111,verify,Bool.and_eq_true];exact ⟨certR11110110101110,certR11110110101111⟩

def treeR111101101011 : Branch := .fork .mass treeR1111011010110 treeR1111011010111
def regionR111101101011 : Region := ⟨⟨13,14,16⟩,⟨9,10,16⟩,⟨15,16,16⟩⟩
theorem certR111101101011 : verify regionR111101101011 treeR111101101011=true :=
  by rw [treeR111101101011,verify,Bool.and_eq_true];exact ⟨certR1111011010110,certR1111011010111⟩

def treeR11110110101 : Branch := .fork .arm treeR111101101010 treeR111101101011
def regionR11110110101 : Region := ⟨⟨13,14,16⟩,⟨4,5,8⟩,⟨15,16,16⟩⟩
theorem certR11110110101 : verify regionR11110110101 treeR11110110101=true :=
  by rw [treeR11110110101,verify,Bool.and_eq_true];exact ⟨certR111101101010,certR111101101011⟩

def treeR1111011010 : Branch := .fork .prob treeR11110110100 treeR11110110101
def regionR1111011010 : Region := ⟨⟨6,7,8⟩,⟨4,5,8⟩,⟨15,16,16⟩⟩
theorem certR1111011010 : verify regionR1111011010 treeR1111011010=true :=
  by rw [treeR1111011010,verify,Bool.and_eq_true];exact ⟨certR11110110100,certR11110110101⟩

def treeR1111011011 : Branch :=
  (.fork .prob
    (.node .a)
    (.node .d))
def regionR1111011011 : Region := ⟨⟨6,7,8⟩,⟨5,6,8⟩,⟨15,16,16⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR1111011011 : verify regionR1111011011 treeR1111011011=true := by decide +kernel

def treeR111101101 : Branch := .fork .arm treeR1111011010 treeR1111011011
def regionR111101101 : Region := ⟨⟨6,7,8⟩,⟨2,3,4⟩,⟨15,16,16⟩⟩
theorem certR111101101 : verify regionR111101101 treeR111101101=true :=
  by rw [treeR111101101,verify,Bool.and_eq_true];exact ⟨certR1111011010,certR1111011011⟩

def treeR11110110 : Branch := .fork .mass treeR111101100 treeR111101101
def regionR11110110 : Region := ⟨⟨6,7,8⟩,⟨2,3,4⟩,⟨7,8,8⟩⟩
theorem certR11110110 : verify regionR11110110 treeR11110110=true :=
  by rw [treeR11110110,verify,Bool.and_eq_true];exact ⟨certR111101100,certR111101101⟩

def treeR11110111000 : Branch :=
  (.node .d)
def regionR11110111000 : Region := ⟨⟨14,15,16⟩,⟨4,5,8⟩,⟨14,15,16⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR11110111000 : verify regionR11110111000 treeR11110111000=true := by decide +kernel

def treeR111101110010 : Branch :=
  (.fork .arm
    (.fork .prob
      (.fork .mass
        (.fork .prob
          (.node .e)
          (.fork .arm
            (.fork .mass
              (.node .d)
              (.fork .prob
                (.node .e)
                (.node .f)))
            (.node .e)))
        (.fork .prob
          (.fork .mass
            (.fork .prob
              (.node .e)
              (.node .f))
            (.node .f))
          (.node .f)))
      (.fork .mass
        (.fork .prob
          (.fork .mass
            (.node .e)
            (.node .f))
          (.node .f))
        (.node .f)))
    (.node .e))
def regionR111101110010 : Region := ⟨⟨14,15,16⟩,⟨8,9,16⟩,⟨15,16,16⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR111101110010 : verify regionR111101110010 treeR111101110010=true := by decide +kernel

def treeR111101110011 : Branch :=
  (.fork .prob
    (.fork .arm
      (.node .e)
      (.fork .mass
        (.node .d)
        (.node .e)))
    (.node .e))
def regionR111101110011 : Region := ⟨⟨14,15,16⟩,⟨9,10,16⟩,⟨15,16,16⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR111101110011 : verify regionR111101110011 treeR111101110011=true := by decide +kernel

def treeR11110111001 : Branch := .fork .arm treeR111101110010 treeR111101110011
def regionR11110111001 : Region := ⟨⟨14,15,16⟩,⟨4,5,8⟩,⟨15,16,16⟩⟩
theorem certR11110111001 : verify regionR11110111001 treeR11110111001=true :=
  by rw [treeR11110111001,verify,Bool.and_eq_true];exact ⟨certR111101110010,certR111101110011⟩

def treeR1111011100 : Branch := .fork .mass treeR11110111000 treeR11110111001
def regionR1111011100 : Region := ⟨⟨14,15,16⟩,⟨4,5,8⟩,⟨7,8,8⟩⟩
theorem certR1111011100 : verify regionR1111011100 treeR1111011100=true :=
  by rw [treeR1111011100,verify,Bool.and_eq_true];exact ⟨certR11110111000,certR11110111001⟩

def treeR1111011101 : Branch :=
  (.fork .arm
    (.fork .mass
      (.fork .arm
        (.fork .mass
          (.node .d)
          (.fork .prob
            (.fork .arm
              (.fork .mass
                (.node .d)
                (.node .f))
              (.node .d))
            (.node .f)))
        (.node .d))
      (.node .f))
    (.fork .mass
      (.node .d)
      (.node .e)))
def regionR1111011101 : Region := ⟨⟨15,16,16⟩,⟨4,5,8⟩,⟨7,8,8⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR1111011101 : verify regionR1111011101 treeR1111011101=true := by decide +kernel

def treeR111101110 : Branch := .fork .prob treeR1111011100 treeR1111011101
def regionR111101110 : Region := ⟨⟨7,8,8⟩,⟨4,5,8⟩,⟨7,8,8⟩⟩
theorem certR111101110 : verify regionR111101110 treeR111101110=true :=
  by rw [treeR111101110,verify,Bool.and_eq_true];exact ⟨certR1111011100,certR1111011101⟩

def treeR111101111 : Branch :=
  (.node .d)
def regionR111101111 : Region := ⟨⟨7,8,8⟩,⟨5,6,8⟩,⟨7,8,8⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR111101111 : verify regionR111101111 treeR111101111=true := by decide +kernel

def treeR11110111 : Branch := .fork .arm treeR111101110 treeR111101111
def regionR11110111 : Region := ⟨⟨7,8,8⟩,⟨2,3,4⟩,⟨7,8,8⟩⟩
theorem certR11110111 : verify regionR11110111 treeR11110111=true :=
  by rw [treeR11110111,verify,Bool.and_eq_true];exact ⟨certR111101110,certR111101111⟩

def treeR1111011 : Branch := .fork .prob treeR11110110 treeR11110111
def regionR1111011 : Region := ⟨⟨3,4,4⟩,⟨2,3,4⟩,⟨7,8,8⟩⟩
theorem certR1111011 : verify regionR1111011 treeR1111011=true :=
  by rw [treeR1111011,verify,Bool.and_eq_true];exact ⟨certR11110110,certR11110111⟩

def treeR111101 : Branch := .fork .mass treeR1111010 treeR1111011
def regionR111101 : Region := ⟨⟨3,4,4⟩,⟨2,3,4⟩,⟨3,4,4⟩⟩
theorem certR111101 : verify regionR111101 treeR111101=true :=
  by rw [treeR111101,verify,Bool.and_eq_true];exact ⟨certR1111010,certR1111011⟩

def treeR11110 : Branch := .fork .mass treeR111100 treeR111101
def regionR11110 : Region := ⟨⟨3,4,4⟩,⟨2,3,4⟩,⟨1,2,2⟩⟩
theorem certR11110 : verify regionR11110 treeR11110=true :=
  by rw [treeR11110,verify,Bool.and_eq_true];exact ⟨certR111100,certR111101⟩

def treeR11111 : Branch :=
  (.fork .mass
    (.node .c)
    (.fork .prob
      (.fork .mass
        (.node .a)
        (.node .a))
      (.node .c)))
def regionR11111 : Region := ⟨⟨3,4,4⟩,⟨3,4,4⟩,⟨1,2,2⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem certR11111 : verify regionR11111 treeR11111=true := by decide +kernel

def treeR1111 : Branch := .fork .arm treeR11110 treeR11111
def regionR1111 : Region := ⟨⟨3,4,4⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩
theorem certR1111 : verify regionR1111 treeR1111=true :=
  by rw [treeR1111,verify,Bool.and_eq_true];exact ⟨certR11110,certR11111⟩

def treeR111 : Branch := .fork .prob treeR1110 treeR1111
def regionR111 : Region := ⟨⟨1,2,2⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩
theorem certR111 : verify regionR111 treeR111=true :=
  by rw [treeR111,verify,Bool.and_eq_true];exact ⟨certR1110,certR1111⟩

def treeR11 : Branch := .fork .arm treeR110 treeR111
def regionR11 : Region := ⟨⟨1,2,2⟩,⟨0,1,1⟩,⟨1,2,2⟩⟩
theorem certR11 : verify regionR11 treeR11=true :=
  by rw [treeR11,verify,Bool.and_eq_true];exact ⟨certR110,certR111⟩

def treeR1 : Branch := .fork .mass treeR10 treeR11
def regionR1 : Region := ⟨⟨1,2,2⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩
theorem certR1 : verify regionR1 treeR1=true :=
  by rw [treeR1,verify,Bool.and_eq_true];exact ⟨certR10,certR11⟩

def treeR : Branch := .fork .prob treeR0 treeR1
def regionR : Region := unit
theorem certR : verify regionR treeR=true :=
  by rw [treeR,verify,Bool.and_eq_true];exact ⟨certR0,certR1⟩

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
