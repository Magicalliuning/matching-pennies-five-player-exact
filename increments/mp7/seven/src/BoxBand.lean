import OuterResult
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.BandProof
open FourDim FourDim.Law
inductive Route where
  | tall | bad | top | j | k | low | lowd | sq | half

def pol (t s u q : Law) (i : Route) : Law :=
  let r : Law := t*t
  let vR : Law := 40000*r-1
  let vF : Law := 2*(1-t)
  let vW : Law := 1-(2*t-1)*s
  let vN : Law := 44*vF*u
  let vH : Law := 43*t*(vW-u*(1-s))+vF*u
  let vA : Law := 45*t*(vW*q*q-u*(1-s))
  let vJ : Law := 20000*(1-r-r*vF*s)+1
  let vG : Law := 8*r*u*vJ
  let vK : Law := 12380
  let vC : Law := vR*(u-1+vF*s)
  let vD : Law := u*(40000*u-vR)
  match i with
  | .tall => vR*vW-u*(40000*(2*t-r*(1+s))+3)
  | .bad => 0-1000000*vA-1
  | .top => q*q-u
  | .j => vK*((3*vN-3*vH)*vD+vN*vC)-vG*vN*vD
  | .k => 50*vK*((7*vN-8*vH)*vD+3*vN*vC)-101*vG*vN*vD
  | .low => vK*(100+231*q*q)*(4*vN-4*vA)-400*vG*vN
  | .lowd => vK*(100+231*q*q)*(400*vN-200*vA-79*s*vN)-40000*vG*vN
  | .sq => vK*(1+q)*(9*vN-4*vH-14*vA)-5*vG*vN
  | .half => vK*(4+3*q)*(9*vN-4*vH-7*vA)-20*vG*vN

noncomputable def scalar (t s u q : ℝ) (i : Route) : ℝ :=
  let r : ℝ := t*t
  let vR : ℝ := 40000*r-1
  let vF : ℝ := 2*(1-t)
  let vW : ℝ := 1-(2*t-1)*s
  let vN : ℝ := 44*vF*u
  let vH : ℝ := 43*t*(vW-u*(1-s))+vF*u
  let vA : ℝ := 45*t*(vW*q*q-u*(1-s))
  let vJ : ℝ := 20000*(1-r-r*vF*s)+1
  let vG : ℝ := 8*r*u*vJ
  let vK : ℝ := 12380
  let vC : ℝ := vR*(u-1+vF*s)
  let vD : ℝ := u*(40000*u-vR)
  match i with
  | .tall => vR*vW-u*(40000*(2*t-r*(1+s))+3)
  | .bad => 0-1000000*vA-1
  | .top => q*q-u
  | .j => vK*((3*vN-3*vH)*vD+vN*vC)-vG*vN*vD
  | .k => 50*vK*((7*vN-8*vH)*vD+3*vN*vC)-101*vG*vN*vD
  | .low => vK*(100+231*q*q)*(4*vN-4*vA)-400*vG*vN
  | .lowd => vK*(100+231*q*q)*(400*vN-200*vA-79*s*vN)-40000*vG*vN
  | .sq => vK*(1+q)*(9*vN-4*vH-14*vA)-5*vG*vN
  | .half => vK*(4+3*q)*(9*vN-4*vH-7*vA)-20*vG*vN

def testAt (B : Region) (i : Route) :=
  Law.test 480 B (pol left middle right extra i)
lemma eval_scalar (t s u q : ℝ) (i : Route) :
    Law.eval ⟨t,s,u,q⟩ (pol left middle right extra i)=scalar t s u q i := by
  cases i <;> simp only [pol,scalar,Law.minus,Nat.cast_zero,Law.eval,Nat.cast_one,Nat.cast_ofNat]

def boxR0 : Region := ⟨⟨6399,6500,10000⟩,⟨31,100,100⟩,⟨0,1,2⟩,⟨1,20,20⟩⟩
def treeR0 : Channel.Grid Route := (.leaf .tall)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR0 : FourDim.run testAt boxR0 treeR0=true := by
  decide +kernel

def boxR100 : Region := ⟨⟨6399,6500,10000⟩,⟨62,131,200⟩,⟨1,2,2⟩,⟨2,21,40⟩⟩
def treeR100 : Channel.Grid Route := (.split .mass (.split .gap (.leaf .bad) (.split .mass (.leaf .low) (.leaf .sq))) (.leaf .bad))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR100 : FourDim.run testAt boxR100 treeR100=true := by
  decide +kernel

def boxR10100 : Region := ⟨⟨6399,6500,10000⟩,⟨131,200,200⟩,⟨4,5,8⟩,⟨2,21,40⟩⟩
def treeR10100 : Channel.Grid Route := (.leaf .low)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR10100 : FourDim.run testAt boxR10100 treeR10100=true := by
  decide +kernel

def boxR101010 : Region := ⟨⟨6399,6500,10000⟩,⟨262,331,400⟩,⟨5,6,8⟩,⟨2,21,40⟩⟩
def treeR101010 : Channel.Grid Route := (.leaf .half)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR101010 : FourDim.run testAt boxR101010 treeR101010=true := by
  decide +kernel

def boxR1010110 : Region := ⟨⟨6399,6500,10000⟩,⟨331,400,400⟩,⟨5,6,8⟩,⟨4,23,80⟩⟩
def treeR1010110 : Channel.Grid Route := (.split .gap (.split .arm (.leaf .bad) (.split .mass (.leaf .sq) (.split .gap (.split .arm (.leaf .bad) (.split .mass (.leaf .sq) (.split .gap (.split .arm (.leaf .bad) (.split .gap (.split .arm (.leaf .bad) (.split .arm (.leaf .bad) (.split .mass (.split .prob (.leaf .j) (.leaf .sq)) (.leaf .j)))) (.leaf .sq))) (.leaf .sq)))) (.leaf .sq)))) (.leaf .half))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1010110 : FourDim.run testAt boxR1010110 treeR1010110=true := by
  decide +kernel

def boxR1010111 : Region := ⟨⟨6399,6500,10000⟩,⟨331,400,400⟩,⟨5,6,8⟩,⟨23,42,80⟩⟩
def treeR1010111 : Channel.Grid Route := (.split .gap (.split .mass (.leaf .low) (.leaf .half)) (.leaf .low))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1010111 : FourDim.run testAt boxR1010111 treeR1010111=true := by
  decide +kernel

def boxR101011 : Region := ⟨⟨6399,6500,10000⟩,⟨331,400,400⟩,⟨5,6,8⟩,⟨2,21,40⟩⟩
def treeR101011 : Channel.Grid Route := .split .gap treeR1010110 treeR1010111
theorem certR101011 : FourDim.run testAt boxR101011 treeR101011=true := by
  rw [treeR101011,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1010110,certR1010111⟩

def boxR10101 : Region := ⟨⟨6399,6500,10000⟩,⟨131,200,200⟩,⟨5,6,8⟩,⟨2,21,40⟩⟩
def treeR10101 : Channel.Grid Route := .split .arm treeR101010 treeR101011
theorem certR10101 : FourDim.run testAt boxR10101 treeR10101=true := by
  rw [treeR10101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR101010,certR101011⟩

def boxR1010 : Region := ⟨⟨6399,6500,10000⟩,⟨131,200,200⟩,⟨2,3,4⟩,⟨2,21,40⟩⟩
def treeR1010 : Channel.Grid Route := .split .mass treeR10100 treeR10101
theorem certR1010 : FourDim.run testAt boxR1010 treeR1010=true := by
  rw [treeR1010,FourDim.run,Bool.and_eq_true]
  exact ⟨certR10100,certR10101⟩

def boxR10110 : Region := ⟨⟨6399,6500,10000⟩,⟨262,331,400⟩,⟨3,4,4⟩,⟨2,21,40⟩⟩
def treeR10110 : Channel.Grid Route := (.leaf .sq)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR10110 : FourDim.run testAt boxR10110 treeR10110=true := by
  decide +kernel

def boxR1011100 : Region := ⟨⟨6399,6500,10000⟩,⟨331,400,400⟩,⟨6,7,8⟩,⟨4,23,80⟩⟩
def treeR1011100 : Channel.Grid Route := (.split .arm (.leaf .bad) (.split .mass (.split .gap (.split .arm (.leaf .bad) (.split .mass (.split .gap (.split .arm (.leaf .bad) (.split .mass (.split .arm (.leaf .sq) (.leaf .j)) (.leaf .k))) (.leaf .sq)) (.leaf .k))) (.leaf .half)) (.leaf .k)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1011100 : FourDim.run testAt boxR1011100 treeR1011100=true := by
  decide +kernel

def boxR10111010 : Region := ⟨⟨6399,6500,10000⟩,⟨331,400,400⟩,⟨6,7,8⟩,⟨46,65,160⟩⟩
def treeR10111010 : Channel.Grid Route := (.split .arm (.leaf .sq) (.split .mass (.leaf .half) (.leaf .k)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR10111010 : FourDim.run testAt boxR10111010 treeR10111010=true := by
  decide +kernel

def boxR101110110 : Region := ⟨⟨6399,6500,10000⟩,⟨662,731,800⟩,⟨6,7,8⟩,⟨65,84,160⟩⟩
def treeR101110110 : Channel.Grid Route := (.split .gap (.leaf .half) (.split .arm (.leaf .half) (.split .gap (.leaf .half) (.split .arm (.leaf .half) (.split .gap (.leaf .half) (.split .arm (.leaf .half) (.split .mass (.split .mass (.leaf .low) (.leaf .half)) (.leaf .k))))))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR101110110 : FourDim.run testAt boxR101110110 treeR101110110=true := by
  decide +kernel

def boxR10111011100 : Region := ⟨⟨6399,6500,10000⟩,⟨731,800,800⟩,⟨12,13,16⟩,⟨130,149,320⟩⟩
def treeR10111011100 : Channel.Grid Route := (.split .arm (.leaf .half) (.split .mass (.split .gap (.split .arm (.leaf .half) (.split .arm (.leaf .half) (.leaf .j))) (.split .mass (.leaf .low) (.split .arm (.split .gap (.leaf .half) (.split .gap (.leaf .half) (.leaf .low))) (.leaf .k)))) (.leaf .k)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR10111011100 : FourDim.run testAt boxR10111011100 treeR10111011100=true := by
  decide +kernel

def boxR101110111010 : Region := ⟨⟨6399,6500,10000⟩,⟨731,800,800⟩,⟨24,25,32⟩,⟨149,168,320⟩⟩
def treeR101110111010 : Channel.Grid Route := (.leaf .low)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR101110111010 : FourDim.run testAt boxR101110111010 treeR101110111010=true := by
  decide +kernel

def boxR101110111011 : Region := ⟨⟨6399,6500,10000⟩,⟨731,800,800⟩,⟨25,26,32⟩,⟨149,168,320⟩⟩
def treeR101110111011 : Channel.Grid Route := (.split .arm (.split .gap (.split .arm (.leaf .half) (.split .mass (.split .gap (.leaf .half) (.split .arm (.leaf .half) (.split .prob (.leaf .k) (.leaf .low)))) (.leaf .k))) (.split .mass (.leaf .low) (.split .arm (.split .gap (.split .arm (.leaf .half) (.split .arm (.leaf .half) (.leaf .k))) (.split .mass (.leaf .low) (.split .prob (.leaf .k) (.leaf .low)))) (.leaf .k)))) (.leaf .k))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR101110111011 : FourDim.run testAt boxR101110111011 treeR101110111011=true := by
  decide +kernel

def boxR10111011101 : Region := ⟨⟨6399,6500,10000⟩,⟨731,800,800⟩,⟨12,13,16⟩,⟨149,168,320⟩⟩
def treeR10111011101 : Channel.Grid Route := .split .mass treeR101110111010 treeR101110111011
theorem certR10111011101 : FourDim.run testAt boxR10111011101 treeR10111011101=true := by
  rw [treeR10111011101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR101110111010,certR101110111011⟩

def boxR1011101110 : Region := ⟨⟨6399,6500,10000⟩,⟨731,800,800⟩,⟨12,13,16⟩,⟨65,84,160⟩⟩
def treeR1011101110 : Channel.Grid Route := .split .gap treeR10111011100 treeR10111011101
theorem certR1011101110 : FourDim.run testAt boxR1011101110 treeR1011101110=true := by
  rw [treeR1011101110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR10111011100,certR10111011101⟩

def boxR1011101111 : Region := ⟨⟨6399,6500,10000⟩,⟨731,800,800⟩,⟨13,14,16⟩,⟨65,84,160⟩⟩
def treeR1011101111 : Channel.Grid Route := (.leaf .k)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1011101111 : FourDim.run testAt boxR1011101111 treeR1011101111=true := by
  decide +kernel

def boxR101110111 : Region := ⟨⟨6399,6500,10000⟩,⟨731,800,800⟩,⟨6,7,8⟩,⟨65,84,160⟩⟩
def treeR101110111 : Channel.Grid Route := .split .mass treeR1011101110 treeR1011101111
theorem certR101110111 : FourDim.run testAt boxR101110111 treeR101110111=true := by
  rw [treeR101110111,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1011101110,certR1011101111⟩

def boxR10111011 : Region := ⟨⟨6399,6500,10000⟩,⟨331,400,400⟩,⟨6,7,8⟩,⟨65,84,160⟩⟩
def treeR10111011 : Channel.Grid Route := .split .arm treeR101110110 treeR101110111
theorem certR10111011 : FourDim.run testAt boxR10111011 treeR10111011=true := by
  rw [treeR10111011,FourDim.run,Bool.and_eq_true]
  exact ⟨certR101110110,certR101110111⟩

def boxR1011101 : Region := ⟨⟨6399,6500,10000⟩,⟨331,400,400⟩,⟨6,7,8⟩,⟨23,42,80⟩⟩
def treeR1011101 : Channel.Grid Route := .split .gap treeR10111010 treeR10111011
theorem certR1011101 : FourDim.run testAt boxR1011101 treeR1011101=true := by
  rw [treeR1011101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR10111010,certR10111011⟩

def boxR101110 : Region := ⟨⟨6399,6500,10000⟩,⟨331,400,400⟩,⟨6,7,8⟩,⟨2,21,40⟩⟩
def treeR101110 : Channel.Grid Route := .split .gap treeR1011100 treeR1011101
theorem certR101110 : FourDim.run testAt boxR101110 treeR101110=true := by
  rw [treeR101110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1011100,certR1011101⟩

def boxR101111 : Region := ⟨⟨6399,6500,10000⟩,⟨331,400,400⟩,⟨7,8,8⟩,⟨2,21,40⟩⟩
def treeR101111 : Channel.Grid Route := (.leaf .k)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR101111 : FourDim.run testAt boxR101111 treeR101111=true := by
  decide +kernel

def boxR10111 : Region := ⟨⟨6399,6500,10000⟩,⟨331,400,400⟩,⟨3,4,4⟩,⟨2,21,40⟩⟩
def treeR10111 : Channel.Grid Route := .split .mass treeR101110 treeR101111
theorem certR10111 : FourDim.run testAt boxR10111 treeR10111=true := by
  rw [treeR10111,FourDim.run,Bool.and_eq_true]
  exact ⟨certR101110,certR101111⟩

def boxR1011 : Region := ⟨⟨6399,6500,10000⟩,⟨131,200,200⟩,⟨3,4,4⟩,⟨2,21,40⟩⟩
def treeR1011 : Channel.Grid Route := .split .arm treeR10110 treeR10111
theorem certR1011 : FourDim.run testAt boxR1011 treeR1011=true := by
  rw [treeR1011,FourDim.run,Bool.and_eq_true]
  exact ⟨certR10110,certR10111⟩

def boxR101 : Region := ⟨⟨6399,6500,10000⟩,⟨131,200,200⟩,⟨1,2,2⟩,⟨2,21,40⟩⟩
def treeR101 : Channel.Grid Route := .split .mass treeR1010 treeR1011
theorem certR101 : FourDim.run testAt boxR101 treeR101=true := by
  rw [treeR101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1010,certR1011⟩

def boxR10 : Region := ⟨⟨6399,6500,10000⟩,⟨31,100,100⟩,⟨1,2,2⟩,⟨2,21,40⟩⟩
def treeR10 : Channel.Grid Route := .split .arm treeR100 treeR101
theorem certR10 : FourDim.run testAt boxR10 treeR10=true := by
  rw [treeR10,FourDim.run,Bool.and_eq_true]
  exact ⟨certR100,certR101⟩

def boxR1100 : Region := ⟨⟨6399,6500,10000⟩,⟨62,131,200⟩,⟨2,3,4⟩,⟨21,40,40⟩⟩
def treeR1100 : Channel.Grid Route := (.split .gap (.split .mass (.leaf .lowd) (.leaf .low)) (.split .gap (.leaf .lowd) (.leaf .top)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1100 : FourDim.run testAt boxR1100 treeR1100=true := by
  decide +kernel

def boxR11010 : Region := ⟨⟨6399,6500,10000⟩,⟨62,131,200⟩,⟨3,4,4⟩,⟨42,61,80⟩⟩
def treeR11010 : Channel.Grid Route := (.split .arm (.leaf .half) (.split .gap (.leaf .sq) (.split .mass (.leaf .low) (.split .arm (.leaf .half) (.split .mass (.split .mass (.leaf .low) (.leaf .k)) (.leaf .k))))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11010 : FourDim.run testAt boxR11010 treeR11010=true := by
  decide +kernel

def boxR11011 : Region := ⟨⟨6399,6500,10000⟩,⟨62,131,200⟩,⟨3,4,4⟩,⟨61,80,80⟩⟩
def treeR11011 : Channel.Grid Route := (.split .arm (.split .gap (.leaf .low) (.split .mass (.leaf .lowd) (.split .mass (.leaf .lowd) (.leaf .k)))) (.split .mass (.split .gap (.split .gap (.leaf .low) (.leaf .lowd)) (.leaf .lowd)) (.split .mass (.split .gap (.split .arm (.leaf .low) (.split .gap (.leaf .low) (.split .mass (.leaf .lowd) (.leaf .k)))) (.leaf .lowd)) (.leaf .k))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11011 : FourDim.run testAt boxR11011 treeR11011=true := by
  decide +kernel

def boxR1101 : Region := ⟨⟨6399,6500,10000⟩,⟨62,131,200⟩,⟨3,4,4⟩,⟨21,40,40⟩⟩
def treeR1101 : Channel.Grid Route := .split .gap treeR11010 treeR11011
theorem certR1101 : FourDim.run testAt boxR1101 treeR1101=true := by
  rw [treeR1101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11010,certR11011⟩

def boxR110 : Region := ⟨⟨6399,6500,10000⟩,⟨62,131,200⟩,⟨1,2,2⟩,⟨21,40,40⟩⟩
def treeR110 : Channel.Grid Route := .split .mass treeR1100 treeR1101
theorem certR110 : FourDim.run testAt boxR110 treeR110=true := by
  rw [treeR110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1100,certR1101⟩

def boxR1110 : Region := ⟨⟨6399,6500,10000⟩,⟨131,200,200⟩,⟨2,3,4⟩,⟨21,40,40⟩⟩
def treeR1110 : Channel.Grid Route := (.split .gap (.split .gap (.leaf .low) (.leaf .lowd)) (.split .gap (.leaf .lowd) (.leaf .top)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1110 : FourDim.run testAt boxR1110 treeR1110=true := by
  decide +kernel

def boxR1111000 : Region := ⟨⟨6399,6500,10000⟩,⟨262,331,400⟩,⟨6,7,8⟩,⟨42,61,80⟩⟩
def treeR1111000 : Channel.Grid Route := (.split .gap (.split .arm (.leaf .half) (.split .mass (.leaf .low) (.split .gap (.leaf .half) (.split .mass (.leaf .low) (.split .mass (.split .arm (.leaf .low) (.split .prob (.leaf .k) (.leaf .low))) (.leaf .k)))))) (.leaf .low))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1111000 : FourDim.run testAt boxR1111000 treeR1111000=true := by
  decide +kernel

def boxR111100100 : Region := ⟨⟨6399,6500,10000⟩,⟨331,400,400⟩,⟨12,13,16⟩,⟨84,103,160⟩⟩
def treeR111100100 : Channel.Grid Route := (.leaf .low)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR111100100 : FourDim.run testAt boxR111100100 treeR111100100=true := by
  decide +kernel

def boxR1111001010 : Region := ⟨⟨6399,6500,10000⟩,⟨662,731,800⟩,⟨13,14,16⟩,⟨84,103,160⟩⟩
def treeR1111001010 : Channel.Grid Route := (.split .mass (.split .gap (.split .arm (.split .gap (.leaf .half) (.split .arm (.leaf .half) (.split .mass (.leaf .low) (.split .prob (.leaf .k) (.leaf .low))))) (.split .mass (.split .gap (.split .arm (.split .gap (.leaf .half) (.leaf .low)) (.split .arm (.split .mass (.split .prob (.leaf .k) (.leaf .low)) (.leaf .k)) (.leaf .k))) (.leaf .low)) (.leaf .k))) (.leaf .low)) (.leaf .k))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1111001010 : FourDim.run testAt boxR1111001010 treeR1111001010=true := by
  decide +kernel

def boxR1111001011 : Region := ⟨⟨6399,6500,10000⟩,⟨731,800,800⟩,⟨13,14,16⟩,⟨84,103,160⟩⟩
def treeR1111001011 : Channel.Grid Route := (.leaf .k)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1111001011 : FourDim.run testAt boxR1111001011 treeR1111001011=true := by
  decide +kernel

def boxR111100101 : Region := ⟨⟨6399,6500,10000⟩,⟨331,400,400⟩,⟨13,14,16⟩,⟨84,103,160⟩⟩
def treeR111100101 : Channel.Grid Route := .split .arm treeR1111001010 treeR1111001011
theorem certR111100101 : FourDim.run testAt boxR111100101 treeR111100101=true := by
  rw [treeR111100101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111001010,certR1111001011⟩

def boxR11110010 : Region := ⟨⟨6399,6500,10000⟩,⟨331,400,400⟩,⟨6,7,8⟩,⟨84,103,160⟩⟩
def treeR11110010 : Channel.Grid Route := .split .mass treeR111100100 treeR111100101
theorem certR11110010 : FourDim.run testAt boxR11110010 treeR11110010=true := by
  rw [treeR11110010,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111100100,certR111100101⟩

def boxR11110011 : Region := ⟨⟨6399,6500,10000⟩,⟨331,400,400⟩,⟨6,7,8⟩,⟨103,122,160⟩⟩
def treeR11110011 : Channel.Grid Route := (.split .arm (.split .mass (.leaf .low) (.split .mass (.leaf .low) (.leaf .k))) (.split .mass (.split .gap (.leaf .low) (.leaf .lowd)) (.leaf .k)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11110011 : FourDim.run testAt boxR11110011 treeR11110011=true := by
  decide +kernel

def boxR1111001 : Region := ⟨⟨6399,6500,10000⟩,⟨331,400,400⟩,⟨6,7,8⟩,⟨42,61,80⟩⟩
def treeR1111001 : Channel.Grid Route := .split .gap treeR11110010 treeR11110011
theorem certR1111001 : FourDim.run testAt boxR1111001 treeR1111001=true := by
  rw [treeR1111001,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11110010,certR11110011⟩

def boxR111100 : Region := ⟨⟨6399,6500,10000⟩,⟨131,200,200⟩,⟨6,7,8⟩,⟨42,61,80⟩⟩
def treeR111100 : Channel.Grid Route := .split .arm treeR1111000 treeR1111001
theorem certR111100 : FourDim.run testAt boxR111100 treeR111100=true := by
  rw [treeR111100,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111000,certR1111001⟩

def boxR111101 : Region := ⟨⟨6399,6500,10000⟩,⟨131,200,200⟩,⟨6,7,8⟩,⟨61,80,80⟩⟩
def treeR111101 : Channel.Grid Route := (.split .gap (.split .mass (.leaf .lowd) (.split .gap (.split .mass (.leaf .lowd) (.split .arm (.split .gap (.leaf .low) (.leaf .lowd)) (.leaf .k))) (.leaf .lowd))) (.leaf .lowd))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR111101 : FourDim.run testAt boxR111101 treeR111101=true := by
  decide +kernel

def boxR11110 : Region := ⟨⟨6399,6500,10000⟩,⟨131,200,200⟩,⟨6,7,8⟩,⟨21,40,40⟩⟩
def treeR11110 : Channel.Grid Route := .split .gap treeR111100 treeR111101
theorem certR11110 : FourDim.run testAt boxR11110 treeR11110=true := by
  rw [treeR11110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111100,certR111101⟩

def boxR11111 : Region := ⟨⟨6399,6500,10000⟩,⟨131,200,200⟩,⟨7,8,8⟩,⟨21,40,40⟩⟩
def treeR11111 : Channel.Grid Route := (.leaf .k)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11111 : FourDim.run testAt boxR11111 treeR11111=true := by
  decide +kernel

def boxR1111 : Region := ⟨⟨6399,6500,10000⟩,⟨131,200,200⟩,⟨3,4,4⟩,⟨21,40,40⟩⟩
def treeR1111 : Channel.Grid Route := .split .mass treeR11110 treeR11111
theorem certR1111 : FourDim.run testAt boxR1111 treeR1111=true := by
  rw [treeR1111,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11110,certR11111⟩

def boxR111 : Region := ⟨⟨6399,6500,10000⟩,⟨131,200,200⟩,⟨1,2,2⟩,⟨21,40,40⟩⟩
def treeR111 : Channel.Grid Route := .split .mass treeR1110 treeR1111
theorem certR111 : FourDim.run testAt boxR111 treeR111=true := by
  rw [treeR111,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1110,certR1111⟩

def boxR11 : Region := ⟨⟨6399,6500,10000⟩,⟨31,100,100⟩,⟨1,2,2⟩,⟨21,40,40⟩⟩
def treeR11 : Channel.Grid Route := .split .arm treeR110 treeR111
theorem certR11 : FourDim.run testAt boxR11 treeR11=true := by
  rw [treeR11,FourDim.run,Bool.and_eq_true]
  exact ⟨certR110,certR111⟩

def boxR1 : Region := ⟨⟨6399,6500,10000⟩,⟨31,100,100⟩,⟨1,2,2⟩,⟨1,20,20⟩⟩
def treeR1 : Channel.Grid Route := .split .gap treeR10 treeR11
theorem certR1 : FourDim.run testAt boxR1 treeR1=true := by
  rw [treeR1,FourDim.run,Bool.and_eq_true]
  exact ⟨certR10,certR11⟩

def boxR : Region := ⟨⟨6399,6500,10000⟩,⟨31,100,100⟩,⟨0,1,1⟩,⟨1,20,20⟩⟩
def treeR : Channel.Grid Route := .split .mass treeR0 treeR1
theorem certR : FourDim.run testAt boxR treeR=true := by
  rw [treeR,FourDim.run,Bool.and_eq_true]
  exact ⟨certR0,certR1⟩

theorem options {t s u q : ℝ} (ht : Band t) (hs : s∈Set.Ioc (31/100:ℝ) 1)
    (hu : u∈Set.Ioc (0:ℝ) 1) (hq : q∈Set.Ioc (1/20:ℝ) 1) :
    ∃ i, 0≤scalar t s u q i := by
  have hP : Law.on boxR ⟨t,s,u,q⟩ := by
    norm_num [Law.on,boxR,Petal.Segment.inside]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;>
      linarith only [ht.1,ht.2,hs.1,hs.2,hu.1,hu.2,hq.1,hq.2]
  obtain ⟨B,i,hb,he⟩ := FourDim.cover hP certR
  refine ⟨i,?_⟩
  rw [←eval_scalar]
  exact Law.nonneg hb he

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.BandProof
