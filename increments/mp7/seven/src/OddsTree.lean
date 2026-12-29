import ExtremeResult
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Odds
open FourDim FourDim.Law
inductive Route where
  | tall | bad | top | j | k | low | lowd | sq | half | cheap | small | near | tilt | pos | range1 | range2 | near2 | near3 | near4 | near5 | near6 | tiny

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
  let vL : Law := 400*u-1
  let vX : Law := 399*t
  match i with
  | .cheap => vK-vG
  | .tall => vR*vW-u*(40000*(2*t-r*(1+s))+3)
  | .bad => 0-1000000*vA-1
  | .top => q*q-u
  | .j => vK*((3*vN-3*vH)*vD+vN*vC)-vG*vN*vD
  | .k => 50*vK*((7*vN-8*vH)*vD+3*vN*vC)-101*vG*vN*vD
  | .low => vK*(100+231*q*q)*(4*vN-4*vA)-400*vG*vN
  | .lowd => vK*(100+231*q*q)*((4*vN-2*vA)*(40000-vR)-(80000*t-2*vR)*s*vN)-400*vG*vN*(40000-vR)
  | .sq => vK*(1+q)*(9*vN-4*vH-14*vA)-5*vG*vN
  | .half => vK*(4+3*q)*(9*vN-4*vH-7*vA)-20*vG*vN
  | .small => 10000*(400*u*(1-s)-vW)-1
  | .tiny => 1-20*q
  | .tilt => vK*vL*(12*vL-7*vX)-5*vG*(vL*vL+(vL-vX)^2)
  | .range1 => 100*vX-87*vL
  | .range2 => vL-vX
  | .pos => vL-1
  | .near4 => 50*20000*(1-r-r*vF*s)-43*(40000*t-vR)*u
  | .near5 => 100*u-60
  | .near6 => 100*s-99
  | .near => 1000*t-610
  | .near2 => 670-1000*t
  | .near3 => 1000*(t-u)+16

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
  let vL : ℝ := 400*u-1
  let vX : ℝ := 399*t
  match i with
  | .cheap => vK-vG
  | .tall => vR*vW-u*(40000*(2*t-r*(1+s))+3)
  | .bad => 0-1000000*vA-1
  | .top => q*q-u
  | .j => vK*((3*vN-3*vH)*vD+vN*vC)-vG*vN*vD
  | .k => 50*vK*((7*vN-8*vH)*vD+3*vN*vC)-101*vG*vN*vD
  | .low => vK*(100+231*q*q)*(4*vN-4*vA)-400*vG*vN
  | .lowd => vK*(100+231*q*q)*((4*vN-2*vA)*(40000-vR)-(80000*t-2*vR)*s*vN)-400*vG*vN*(40000-vR)
  | .sq => vK*(1+q)*(9*vN-4*vH-14*vA)-5*vG*vN
  | .half => vK*(4+3*q)*(9*vN-4*vH-7*vA)-20*vG*vN
  | .small => 10000*(400*u*(1-s)-vW)-1
  | .tiny => 1-20*q
  | .tilt => vK*vL*(12*vL-7*vX)-5*vG*(vL*vL+(vL-vX)^2)
  | .range1 => 100*vX-87*vL
  | .range2 => vL-vX
  | .pos => vL-1
  | .near4 => 50*20000*(1-r-r*vF*s)-43*(40000*t-vR)*u
  | .near5 => 100*u-60
  | .near6 => 100*s-99
  | .near => 1000*t-610
  | .near2 => 670-1000*t
  | .near3 => 1000*(t-u)+16

def testAt (B : Region) (i : Route) :=
  let f := fun key => Law.test 540 B (pol left middle right extra key)
  f i && match i with
    | .small => f .tiny
    | .tilt => f .tiny && f .pos && f .range1 && f .range2
    | .near => f .tiny && f .near2 && f .near3 && f .near4 && f .near5 && f .near6
    | .tall | .bad | .top | .j | .k | .low | .lowd | .sq | .half | .cheap => true
    | _ => false

def Hit (t s u q : ℝ) (i : Route) :=
  let f := fun key => 0≤scalar t s u q key
  f i ∧ match i with
    | .small => f .tiny
    | .tilt => ((f .tiny ∧ f .pos) ∧ f .range1) ∧ f .range2
    | .near => ((((f .tiny ∧ f .near2) ∧ f .near3) ∧ f .near4) ∧ f .near5) ∧ f .near6
    | .tall | .bad | .top | .j | .k | .low | .lowd | .sq | .half | .cheap => True
    | _ => False
lemma eval_scalar (t s u q : ℝ) (i : Route) :
    Law.eval ⟨t,s,u,q⟩ (pol left middle right extra i)=scalar t s u q i := by
  cases i <;> simp only [pol,scalar,Law.minus,Law.power,Nat.cast_zero,Law.eval,Nat.cast_one,Nat.cast_ofNat]

def boxR0 : Region := ⟨⟨0,1,2⟩,⟨31,100,100⟩,⟨0,1,1⟩,⟨1,20,20⟩⟩
def treeR0 : Channel.Grid Route := (.split .prob (.leaf .cheap) (.split .mass (.split .arm (.split .mass (.leaf .cheap) (.split .mass (.leaf .cheap) (.leaf .lowd))) (.leaf .cheap)) (.split .mass (.split .gap (.leaf .half) (.split .mass (.leaf .lowd) (.leaf .j))) (.leaf .j))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR0 : FourDim.run testAt boxR0 treeR0=true := by
  decide +kernel

def boxR10 : Region := ⟨⟨1,2,2⟩,⟨31,100,100⟩,⟨0,1,2⟩,⟨1,20,20⟩⟩
def treeR10 : Channel.Grid Route := (.split .mass (.leaf .cheap) (.split .gap (.split .gap (.leaf .low) (.split .prob (.leaf .lowd) (.split .prob (.leaf .tall) (.leaf .cheap)))) (.split .gap (.split .arm (.split .prob (.split .mass (.split .prob (.leaf .cheap) (.leaf .tall)) (.leaf .lowd)) (.leaf .tall)) (.split .prob (.split .mass (.leaf .cheap) (.leaf .lowd)) (.leaf .cheap))) (.leaf .top))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR10 : FourDim.run testAt boxR10 treeR10=true := by
  decide +kernel

def boxR1100 : Region := ⟨⟨1,2,2⟩,⟨62,131,200⟩,⟨1,2,2⟩,⟨2,21,40⟩⟩
def treeR1100 : Channel.Grid Route := (.split .mass (.split .prob (.split .gap (.leaf .bad) (.split .mass (.leaf .low) (.leaf .sq))) (.leaf .low)) (.leaf .sq))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1100 : FourDim.run testAt boxR1100 treeR1100=true := by
  decide +kernel

def boxR11010000 : Region := ⟨⟨2,3,4⟩,⟨262,331,400⟩,⟨2,3,4⟩,⟨4,23,80⟩⟩
def treeR11010000 : Channel.Grid Route := (.leaf .bad)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11010000 : FourDim.run testAt boxR11010000 treeR11010000=true := by
  decide +kernel

def boxR110100010 : Region := ⟨⟨2,3,4⟩,⟨662,731,800⟩,⟨2,3,4⟩,⟨4,23,80⟩⟩
def treeR110100010 : Channel.Grid Route := (.leaf .sq)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR110100010 : FourDim.run testAt boxR110100010 treeR110100010=true := by
  decide +kernel

def boxR1101000110 : Region := ⟨⟨4,5,8⟩,⟨731,800,800⟩,⟨2,3,4⟩,⟨4,23,80⟩⟩
def treeR1101000110 : Channel.Grid Route := (.split .mass (.split .mass (.leaf .cheap) (.leaf .half)) (.split .gap (.split .prob (.leaf .j) (.split .mass (.leaf .sq) (.split .gap (.split .arm (.leaf .bad) (.split .prob (.leaf .j) (.split .mass (.leaf .sq) (.split .gap (.split .arm (.leaf .bad) (.split .arm (.leaf .bad) (.leaf .j))) (.leaf .sq))))) (.leaf .sq)))) (.leaf .half)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1101000110 : FourDim.run testAt boxR1101000110 treeR1101000110=true := by
  decide +kernel

def boxR11010001110 : Region := ⟨⟨5,6,8⟩,⟨731,800,800⟩,⟨4,5,8⟩,⟨4,23,80⟩⟩
def treeR11010001110 : Channel.Grid Route := (.split .mass (.leaf .cheap) (.leaf .half))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11010001110 : FourDim.run testAt boxR11010001110 treeR11010001110=true := by
  decide +kernel

def boxR110100011110 : Region := ⟨⟨5,6,8⟩,⟨731,800,800⟩,⟨5,6,8⟩,⟨8,27,160⟩⟩
def treeR110100011110 : Channel.Grid Route := (.split .prob (.split .mass (.leaf .sq) (.split .gap (.split .arm (.leaf .bad) (.split .prob (.split .mass (.leaf .sq) (.split .gap (.split .arm (.leaf .bad) (.split .arm (.leaf .bad) (.split .prob (.split .mass (.split .arm (.leaf .sq) (.leaf .j)) (.leaf .k)) (.split .mass (.leaf .sq) (.split .arm (.leaf .sq) (.leaf .j)))))) (.leaf .sq))) (.leaf .sq))) (.leaf .sq))) (.leaf .sq))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR110100011110 : FourDim.run testAt boxR110100011110 treeR110100011110=true := by
  decide +kernel

def boxR110100011111 : Region := ⟨⟨5,6,8⟩,⟨731,800,800⟩,⟨5,6,8⟩,⟨27,46,160⟩⟩
def treeR110100011111 : Channel.Grid Route := (.leaf .half)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR110100011111 : FourDim.run testAt boxR110100011111 treeR110100011111=true := by
  decide +kernel

def boxR11010001111 : Region := ⟨⟨5,6,8⟩,⟨731,800,800⟩,⟨5,6,8⟩,⟨4,23,80⟩⟩
def treeR11010001111 : Channel.Grid Route := .split .gap treeR110100011110 treeR110100011111
theorem certR11010001111 : FourDim.run testAt boxR11010001111 treeR11010001111=true := by
  rw [treeR11010001111,FourDim.run,Bool.and_eq_true]
  exact ⟨certR110100011110,certR110100011111⟩

def boxR1101000111 : Region := ⟨⟨5,6,8⟩,⟨731,800,800⟩,⟨2,3,4⟩,⟨4,23,80⟩⟩
def treeR1101000111 : Channel.Grid Route := .split .mass treeR11010001110 treeR11010001111
theorem certR1101000111 : FourDim.run testAt boxR1101000111 treeR1101000111=true := by
  rw [treeR1101000111,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11010001110,certR11010001111⟩

def boxR110100011 : Region := ⟨⟨2,3,4⟩,⟨731,800,800⟩,⟨2,3,4⟩,⟨4,23,80⟩⟩
def treeR110100011 : Channel.Grid Route := .split .prob treeR1101000110 treeR1101000111
theorem certR110100011 : FourDim.run testAt boxR110100011 treeR110100011=true := by
  rw [treeR110100011,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1101000110,certR1101000111⟩

def boxR11010001 : Region := ⟨⟨2,3,4⟩,⟨331,400,400⟩,⟨2,3,4⟩,⟨4,23,80⟩⟩
def treeR11010001 : Channel.Grid Route := .split .arm treeR110100010 treeR110100011
theorem certR11010001 : FourDim.run testAt boxR11010001 treeR11010001=true := by
  rw [treeR11010001,FourDim.run,Bool.and_eq_true]
  exact ⟨certR110100010,certR110100011⟩

def boxR1101000 : Region := ⟨⟨2,3,4⟩,⟨131,200,200⟩,⟨2,3,4⟩,⟨4,23,80⟩⟩
def treeR1101000 : Channel.Grid Route := .split .arm treeR11010000 treeR11010001
theorem certR1101000 : FourDim.run testAt boxR1101000 treeR1101000=true := by
  rw [treeR1101000,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11010000,certR11010001⟩

def boxR11010010 : Region := ⟨⟨2,3,4⟩,⟨131,200,200⟩,⟨4,5,8⟩,⟨23,42,80⟩⟩
def treeR11010010 : Channel.Grid Route := (.leaf .low)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11010010 : FourDim.run testAt boxR11010010 treeR11010010=true := by
  decide +kernel

def boxR110100110 : Region := ⟨⟨2,3,4⟩,⟨262,331,400⟩,⟨5,6,8⟩,⟨23,42,80⟩⟩
def treeR110100110 : Channel.Grid Route := (.split .prob (.leaf .half) (.split .gap (.leaf .sq) (.split .mass (.leaf .low) (.leaf .half))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR110100110 : FourDim.run testAt boxR110100110 treeR110100110=true := by
  decide +kernel

def boxR11010011100 : Region := ⟨⟨4,5,8⟩,⟨331,400,400⟩,⟨5,6,8⟩,⟨46,65,160⟩⟩
def treeR11010011100 : Channel.Grid Route := (.split .arm (.leaf .half) (.split .prob (.leaf .j) (.split .mass (.split .mass (.leaf .low) (.leaf .half)) (.leaf .half))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11010011100 : FourDim.run testAt boxR11010011100 treeR11010011100=true := by
  decide +kernel

def boxR11010011101 : Region := ⟨⟨4,5,8⟩,⟨331,400,400⟩,⟨5,6,8⟩,⟨65,84,160⟩⟩
def treeR11010011101 : Channel.Grid Route := (.split .mass (.leaf .low) (.split .prob (.leaf .j) (.split .mass (.leaf .low) (.split .arm (.split .gap (.leaf .half) (.leaf .low)) (.split .prob (.leaf .j) (.split .gap (.split .arm (.leaf .half) (.split .gap (.leaf .half) (.split .prob (.leaf .k) (.split .mass (.leaf .low) (.split .arm (.split .prob (.leaf .k) (.leaf .low)) (.leaf .k)))))) (.leaf .low)))))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11010011101 : FourDim.run testAt boxR11010011101 treeR11010011101=true := by
  decide +kernel

def boxR1101001110 : Region := ⟨⟨4,5,8⟩,⟨331,400,400⟩,⟨5,6,8⟩,⟨23,42,80⟩⟩
def treeR1101001110 : Channel.Grid Route := .split .gap treeR11010011100 treeR11010011101
theorem certR1101001110 : FourDim.run testAt boxR1101001110 treeR1101001110=true := by
  rw [treeR1101001110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11010011100,certR11010011101⟩

def boxR110100111100 : Region := ⟨⟨10,11,16⟩,⟨331,400,400⟩,⟨5,6,8⟩,⟨46,65,160⟩⟩
def treeR110100111100 : Channel.Grid Route := (.split .arm (.leaf .half) (.split .mass (.split .gap (.leaf .half) (.leaf .low)) (.leaf .half)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR110100111100 : FourDim.run testAt boxR110100111100 treeR110100111100=true := by
  decide +kernel

def boxR110100111101 : Region := ⟨⟨10,11,16⟩,⟨331,400,400⟩,⟨5,6,8⟩,⟨65,84,160⟩⟩
def treeR110100111101 : Channel.Grid Route := (.split .mass (.leaf .low) (.split .gap (.split .arm (.leaf .half) (.split .prob (.split .mass (.leaf .low) (.split .arm (.leaf .half) (.split .gap (.split .arm (.leaf .half) (.split .prob (.split .mass (.leaf .low) (.split .arm (.leaf .half) (.leaf .k))) (.leaf .low))) (.leaf .low)))) (.leaf .low))) (.leaf .low)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR110100111101 : FourDim.run testAt boxR110100111101 treeR110100111101=true := by
  decide +kernel

def boxR11010011110 : Region := ⟨⟨10,11,16⟩,⟨331,400,400⟩,⟨5,6,8⟩,⟨23,42,80⟩⟩
def treeR11010011110 : Channel.Grid Route := .split .gap treeR110100111100 treeR110100111101
theorem certR11010011110 : FourDim.run testAt boxR11010011110 treeR11010011110=true := by
  rw [treeR11010011110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR110100111100,certR110100111101⟩

def boxR11010011111 : Region := ⟨⟨11,12,16⟩,⟨331,400,400⟩,⟨5,6,8⟩,⟨23,42,80⟩⟩
def treeR11010011111 : Channel.Grid Route := (.leaf .low)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11010011111 : FourDim.run testAt boxR11010011111 treeR11010011111=true := by
  decide +kernel

def boxR1101001111 : Region := ⟨⟨5,6,8⟩,⟨331,400,400⟩,⟨5,6,8⟩,⟨23,42,80⟩⟩
def treeR1101001111 : Channel.Grid Route := .split .prob treeR11010011110 treeR11010011111
theorem certR1101001111 : FourDim.run testAt boxR1101001111 treeR1101001111=true := by
  rw [treeR1101001111,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11010011110,certR11010011111⟩

def boxR110100111 : Region := ⟨⟨2,3,4⟩,⟨331,400,400⟩,⟨5,6,8⟩,⟨23,42,80⟩⟩
def treeR110100111 : Channel.Grid Route := .split .prob treeR1101001110 treeR1101001111
theorem certR110100111 : FourDim.run testAt boxR110100111 treeR110100111=true := by
  rw [treeR110100111,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1101001110,certR1101001111⟩

def boxR11010011 : Region := ⟨⟨2,3,4⟩,⟨131,200,200⟩,⟨5,6,8⟩,⟨23,42,80⟩⟩
def treeR11010011 : Channel.Grid Route := .split .arm treeR110100110 treeR110100111
theorem certR11010011 : FourDim.run testAt boxR11010011 treeR11010011=true := by
  rw [treeR11010011,FourDim.run,Bool.and_eq_true]
  exact ⟨certR110100110,certR110100111⟩

def boxR1101001 : Region := ⟨⟨2,3,4⟩,⟨131,200,200⟩,⟨2,3,4⟩,⟨23,42,80⟩⟩
def treeR1101001 : Channel.Grid Route := .split .mass treeR11010010 treeR11010011
theorem certR1101001 : FourDim.run testAt boxR1101001 treeR1101001=true := by
  rw [treeR1101001,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11010010,certR11010011⟩

def boxR110100 : Region := ⟨⟨2,3,4⟩,⟨131,200,200⟩,⟨2,3,4⟩,⟨2,21,40⟩⟩
def treeR110100 : Channel.Grid Route := .split .gap treeR1101000 treeR1101001
theorem certR110100 : FourDim.run testAt boxR110100 treeR110100=true := by
  rw [treeR110100,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1101000,certR1101001⟩

def boxR11010100 : Region := ⟨⟨2,3,4⟩,⟨262,331,400⟩,⟨3,4,4⟩,⟨4,23,80⟩⟩
def treeR11010100 : Channel.Grid Route := (.leaf .bad)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11010100 : FourDim.run testAt boxR11010100 treeR11010100=true := by
  decide +kernel

def boxR1101010100 : Region := ⟨⟨4,5,8⟩,⟨331,400,400⟩,⟨6,7,8⟩,⟨4,23,80⟩⟩
def treeR1101010100 : Channel.Grid Route := (.split .prob (.leaf .j) (.split .mass (.split .arm (.leaf .sq) (.split .arm (.split .mass (.leaf .sq) (.leaf .k)) (.leaf .k))) (.leaf .k)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1101010100 : FourDim.run testAt boxR1101010100 treeR1101010100=true := by
  decide +kernel

def boxR11010101010 : Region := ⟨⟨5,6,8⟩,⟨662,731,800⟩,⟨6,7,8⟩,⟨4,23,80⟩⟩
def treeR11010101010 : Channel.Grid Route := (.leaf .bad)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11010101010 : FourDim.run testAt boxR11010101010 treeR11010101010=true := by
  decide +kernel

def boxR110101010110 : Region := ⟨⟨5,6,8⟩,⟨731,800,800⟩,⟨6,7,8⟩,⟨8,27,160⟩⟩
def treeR110101010110 : Channel.Grid Route := (.split .arm (.leaf .bad) (.split .mass (.split .prob (.split .gap (.split .arm (.leaf .bad) (.split .mass (.split .mass (.split .arm (.split .gap (.leaf .bad) (.leaf .sq)) (.leaf .j)) (.leaf .k)) (.leaf .j))) (.split .prob (.split .mass (.leaf .sq) (.leaf .k)) (.leaf .sq))) (.leaf .sq)) (.leaf .k)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR110101010110 : FourDim.run testAt boxR110101010110 treeR110101010110=true := by
  decide +kernel

def boxR110101010111 : Region := ⟨⟨5,6,8⟩,⟨731,800,800⟩,⟨6,7,8⟩,⟨27,46,160⟩⟩
def treeR110101010111 : Channel.Grid Route := (.split .prob (.split .arm (.leaf .sq) (.split .mass (.split .gap (.leaf .sq) (.leaf .half)) (.leaf .k))) (.leaf .sq))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR110101010111 : FourDim.run testAt boxR110101010111 treeR110101010111=true := by
  decide +kernel

def boxR11010101011 : Region := ⟨⟨5,6,8⟩,⟨731,800,800⟩,⟨6,7,8⟩,⟨4,23,80⟩⟩
def treeR11010101011 : Channel.Grid Route := .split .gap treeR110101010110 treeR110101010111
theorem certR11010101011 : FourDim.run testAt boxR11010101011 treeR11010101011=true := by
  rw [treeR11010101011,FourDim.run,Bool.and_eq_true]
  exact ⟨certR110101010110,certR110101010111⟩

def boxR1101010101 : Region := ⟨⟨5,6,8⟩,⟨331,400,400⟩,⟨6,7,8⟩,⟨4,23,80⟩⟩
def treeR1101010101 : Channel.Grid Route := .split .arm treeR11010101010 treeR11010101011
theorem certR1101010101 : FourDim.run testAt boxR1101010101 treeR1101010101=true := by
  rw [treeR1101010101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11010101010,certR11010101011⟩

def boxR110101010 : Region := ⟨⟨2,3,4⟩,⟨331,400,400⟩,⟨6,7,8⟩,⟨4,23,80⟩⟩
def treeR110101010 : Channel.Grid Route := .split .prob treeR1101010100 treeR1101010101
theorem certR110101010 : FourDim.run testAt boxR110101010 treeR110101010=true := by
  rw [treeR110101010,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1101010100,certR1101010101⟩

def boxR110101011 : Region := ⟨⟨2,3,4⟩,⟨331,400,400⟩,⟨7,8,8⟩,⟨4,23,80⟩⟩
def treeR110101011 : Channel.Grid Route := (.leaf .k)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR110101011 : FourDim.run testAt boxR110101011 treeR110101011=true := by
  decide +kernel

def boxR11010101 : Region := ⟨⟨2,3,4⟩,⟨331,400,400⟩,⟨3,4,4⟩,⟨4,23,80⟩⟩
def treeR11010101 : Channel.Grid Route := .split .mass treeR110101010 treeR110101011
theorem certR11010101 : FourDim.run testAt boxR11010101 treeR11010101=true := by
  rw [treeR11010101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR110101010,certR110101011⟩

def boxR1101010 : Region := ⟨⟨2,3,4⟩,⟨131,200,200⟩,⟨3,4,4⟩,⟨4,23,80⟩⟩
def treeR1101010 : Channel.Grid Route := .split .arm treeR11010100 treeR11010101
theorem certR1101010 : FourDim.run testAt boxR1101010 treeR1101010=true := by
  rw [treeR1101010,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11010100,certR11010101⟩

def boxR11010110 : Region := ⟨⟨2,3,4⟩,⟨262,331,400⟩,⟨3,4,4⟩,⟨23,42,80⟩⟩
def treeR11010110 : Channel.Grid Route := (.split .prob (.leaf .sq) (.leaf .sq))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11010110 : FourDim.run testAt boxR11010110 treeR11010110=true := by
  decide +kernel

def boxR11010111000 : Region := ⟨⟨8,9,16⟩,⟨331,400,400⟩,⟨6,7,8⟩,⟨23,42,80⟩⟩
def treeR11010111000 : Channel.Grid Route := (.leaf .j)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11010111000 : FourDim.run testAt boxR11010111000 treeR11010111000=true := by
  decide +kernel

def boxR11010111001 : Region := ⟨⟨9,10,16⟩,⟨331,400,400⟩,⟨6,7,8⟩,⟨23,42,80⟩⟩
def treeR11010111001 : Channel.Grid Route := (.split .mass (.split .gap (.leaf .half) (.split .arm (.leaf .half) (.split .arm (.split .gap (.leaf .half) (.split .prob (.leaf .j) (.split .mass (.split .prob (.leaf .k) (.split .gap (.split .arm (.leaf .half) (.split .mass (.split .prob (.leaf .k) (.leaf .low)) (.leaf .k))) (.split .mass (.leaf .low) (.split .mass (.leaf .low) (.leaf .k))))) (.leaf .k)))) (.leaf .k)))) (.leaf .k))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11010111001 : FourDim.run testAt boxR11010111001 treeR11010111001=true := by
  decide +kernel

def boxR1101011100 : Region := ⟨⟨4,5,8⟩,⟨331,400,400⟩,⟨6,7,8⟩,⟨23,42,80⟩⟩
def treeR1101011100 : Channel.Grid Route := .split .prob treeR11010111000 treeR11010111001
theorem certR1101011100 : FourDim.run testAt boxR1101011100 treeR1101011100=true := by
  rw [treeR1101011100,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11010111000,certR11010111001⟩

def boxR11010111010 : Region := ⟨⟨5,6,8⟩,⟨331,400,400⟩,⟨6,7,8⟩,⟨46,65,160⟩⟩
def treeR11010111010 : Channel.Grid Route := (.split .arm (.leaf .sq) (.split .prob (.split .mass (.leaf .half) (.split .arm (.leaf .half) (.leaf .k))) (.leaf .half)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11010111010 : FourDim.run testAt boxR11010111010 treeR11010111010=true := by
  decide +kernel

def boxR110101110110 : Region := ⟨⟨5,6,8⟩,⟨662,731,800⟩,⟨6,7,8⟩,⟨65,84,160⟩⟩
def treeR110101110110 : Channel.Grid Route := (.split .prob (.split .gap (.leaf .half) (.split .arm (.leaf .half) (.split .gap (.leaf .half) (.split .arm (.leaf .half) (.split .gap (.leaf .half) (.split .arm (.leaf .half) (.split .mass (.split .mass (.leaf .low) (.leaf .half)) (.split .prob (.split .mass (.split .prob (.leaf .k) (.leaf .half)) (.leaf .k)) (.leaf .half))))))))) (.leaf .half))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR110101110110 : FourDim.run testAt boxR110101110110 treeR110101110110=true := by
  decide +kernel

def boxR1101011101110000 : Region := ⟨⟨10,11,16⟩,⟨1462,1531,1600⟩,⟨12,13,16⟩,⟨130,149,320⟩⟩
def treeR1101011101110000 : Channel.Grid Route := (.leaf .half)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1101011101110000 : FourDim.run testAt boxR1101011101110000 treeR1101011101110000=true := by
  decide +kernel

def boxR11010111011100010 : Region := ⟨⟨20,21,32⟩,⟨1531,1600,1600⟩,⟨12,13,16⟩,⟨130,149,320⟩⟩
def treeR11010111011100010 : Channel.Grid Route := (.split .mass (.split .gap (.split .arm (.leaf .half) (.split .arm (.leaf .half) (.leaf .j))) (.split .arm (.split .gap (.leaf .half) (.split .arm (.leaf .half) (.split .gap (.leaf .half) (.split .prob (.split .mass (.leaf .low) (.leaf .k)) (.leaf .low))))) (.split .prob (.leaf .k) (.split .mass (.leaf .low) (.leaf .k))))) (.leaf .k))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11010111011100010 : FourDim.run testAt boxR11010111011100010 treeR11010111011100010=true := by
  decide +kernel

def boxR11010111011100011 : Region := ⟨⟨21,22,32⟩,⟨1531,1600,1600⟩,⟨12,13,16⟩,⟨130,149,320⟩⟩
def treeR11010111011100011 : Channel.Grid Route := (.split .mass (.split .gap (.split .mass (.leaf .low) (.leaf .half)) (.leaf .low)) (.split .arm (.split .arm (.leaf .half) (.leaf .k)) (.leaf .j)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11010111011100011 : FourDim.run testAt boxR11010111011100011 treeR11010111011100011=true := by
  decide +kernel

def boxR1101011101110001 : Region := ⟨⟨10,11,16⟩,⟨1531,1600,1600⟩,⟨12,13,16⟩,⟨130,149,320⟩⟩
def treeR1101011101110001 : Channel.Grid Route := .split .prob treeR11010111011100010 treeR11010111011100011
theorem certR1101011101110001 : FourDim.run testAt boxR1101011101110001 treeR1101011101110001=true := by
  rw [treeR1101011101110001,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11010111011100010,certR11010111011100011⟩

def boxR110101110111000 : Region := ⟨⟨10,11,16⟩,⟨731,800,800⟩,⟨12,13,16⟩,⟨130,149,320⟩⟩
def treeR110101110111000 : Channel.Grid Route := .split .arm treeR1101011101110000 treeR1101011101110001
theorem certR110101110111000 : FourDim.run testAt boxR110101110111000 treeR110101110111000=true := by
  rw [treeR110101110111000,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1101011101110000,certR1101011101110001⟩

def boxR110101110111001000 : Region := ⟨⟨20,21,32⟩,⟨1462,1531,1600⟩,⟨24,25,32⟩,⟨149,168,320⟩⟩
def treeR110101110111001000 : Channel.Grid Route := (.split .gap (.split .arm (.leaf .half) (.split .prob (.split .mass (.leaf .low) (.split .gap (.leaf .half) (.split .arm (.leaf .half) (.split .prob (.split .prob (.leaf .k) (.leaf .low)) (.leaf .low))))) (.leaf .low))) (.leaf .low))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR110101110111001000 : FourDim.run testAt boxR110101110111001000 treeR110101110111001000=true := by
  decide +kernel

def boxR1101011101110010010 : Region := ⟨⟨20,21,32⟩,⟨1462,1531,1600⟩,⟨25,26,32⟩,⟨298,317,640⟩⟩
def treeR1101011101110010010 : Channel.Grid Route := (.split .arm (.leaf .half) (.split .mass (.split .gap (.leaf .half) (.split .arm (.leaf .half) (.split .prob (.leaf .k) (.split .mass (.leaf .low) (.leaf .k))))) (.leaf .k)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1101011101110010010 : FourDim.run testAt boxR1101011101110010010 treeR1101011101110010010=true := by
  decide +kernel

def boxR11010111011100100110 : Region := ⟨⟨20,21,32⟩,⟨2924,2993,3200⟩,⟨25,26,32⟩,⟨317,336,640⟩⟩
def treeR11010111011100100110 : Channel.Grid Route := (.split .prob (.split .mass (.split .gap (.split .arm (.leaf .half) (.split .prob (.leaf .k) (.split .gap (.leaf .half) (.leaf .low)))) (.split .prob (.split .prob (.leaf .k) (.leaf .low)) (.leaf .low))) (.leaf .k)) (.split .mass (.leaf .low) (.split .prob (.split .mass (.split .gap (.split .gap (.leaf .half) (.leaf .low)) (.leaf .low)) (.leaf .k)) (.leaf .low))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11010111011100100110 : FourDim.run testAt boxR11010111011100100110 treeR11010111011100100110=true := by
  decide +kernel

def boxR11010111011100100111 : Region := ⟨⟨20,21,32⟩,⟨2993,3062,3200⟩,⟨25,26,32⟩,⟨317,336,640⟩⟩
def treeR11010111011100100111 : Channel.Grid Route := (.split .mass (.split .prob (.split .arm (.split .prob (.leaf .k) (.split .prob (.leaf .k) (.leaf .low))) (.leaf .k)) (.leaf .low)) (.leaf .k))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11010111011100100111 : FourDim.run testAt boxR11010111011100100111 treeR11010111011100100111=true := by
  decide +kernel

def boxR1101011101110010011 : Region := ⟨⟨20,21,32⟩,⟨1462,1531,1600⟩,⟨25,26,32⟩,⟨317,336,640⟩⟩
def treeR1101011101110010011 : Channel.Grid Route := .split .arm treeR11010111011100100110 treeR11010111011100100111
theorem certR1101011101110010011 : FourDim.run testAt boxR1101011101110010011 treeR1101011101110010011=true := by
  rw [treeR1101011101110010011,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11010111011100100110,certR11010111011100100111⟩

def boxR110101110111001001 : Region := ⟨⟨20,21,32⟩,⟨1462,1531,1600⟩,⟨25,26,32⟩,⟨149,168,320⟩⟩
def treeR110101110111001001 : Channel.Grid Route := .split .gap treeR1101011101110010010 treeR1101011101110010011
theorem certR110101110111001001 : FourDim.run testAt boxR110101110111001001 treeR110101110111001001=true := by
  rw [treeR110101110111001001,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1101011101110010010,certR1101011101110010011⟩

def boxR11010111011100100 : Region := ⟨⟨20,21,32⟩,⟨1462,1531,1600⟩,⟨12,13,16⟩,⟨149,168,320⟩⟩
def treeR11010111011100100 : Channel.Grid Route := .split .mass treeR110101110111001000 treeR110101110111001001
theorem certR11010111011100100 : FourDim.run testAt boxR11010111011100100 treeR11010111011100100=true := by
  rw [treeR11010111011100100,FourDim.run,Bool.and_eq_true]
  exact ⟨certR110101110111001000,certR110101110111001001⟩

def boxR11010111011100101 : Region := ⟨⟨21,22,32⟩,⟨1462,1531,1600⟩,⟨12,13,16⟩,⟨149,168,320⟩⟩
def treeR11010111011100101 : Channel.Grid Route := (.split .mass (.leaf .low) (.split .gap (.split .gap (.leaf .half) (.leaf .low)) (.leaf .low)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11010111011100101 : FourDim.run testAt boxR11010111011100101 treeR11010111011100101=true := by
  decide +kernel

def boxR1101011101110010 : Region := ⟨⟨10,11,16⟩,⟨1462,1531,1600⟩,⟨12,13,16⟩,⟨149,168,320⟩⟩
def treeR1101011101110010 : Channel.Grid Route := .split .prob treeR11010111011100100 treeR11010111011100101
theorem certR1101011101110010 : FourDim.run testAt boxR1101011101110010 treeR1101011101110010=true := by
  rw [treeR1101011101110010,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11010111011100100,certR11010111011100101⟩

def boxR1101011101110011 : Region := ⟨⟨10,11,16⟩,⟨1531,1600,1600⟩,⟨12,13,16⟩,⟨149,168,320⟩⟩
def treeR1101011101110011 : Channel.Grid Route := (.split .prob (.split .mass (.split .gap (.split .prob (.split .arm (.split .mass (.leaf .low) (.split .arm (.split .prob (.leaf .k) (.split .prob (.leaf .k) (.leaf .low))) (.leaf .k))) (.leaf .k)) (.leaf .low)) (.leaf .low)) (.leaf .k)) (.split .mass (.leaf .low) (.split .mass (.leaf .low) (.leaf .k))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1101011101110011 : FourDim.run testAt boxR1101011101110011 treeR1101011101110011=true := by
  decide +kernel

def boxR110101110111001 : Region := ⟨⟨10,11,16⟩,⟨731,800,800⟩,⟨12,13,16⟩,⟨149,168,320⟩⟩
def treeR110101110111001 : Channel.Grid Route := .split .arm treeR1101011101110010 treeR1101011101110011
theorem certR110101110111001 : FourDim.run testAt boxR110101110111001 treeR110101110111001=true := by
  rw [treeR110101110111001,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1101011101110010,certR1101011101110011⟩

def boxR11010111011100 : Region := ⟨⟨10,11,16⟩,⟨731,800,800⟩,⟨12,13,16⟩,⟨65,84,160⟩⟩
def treeR11010111011100 : Channel.Grid Route := .split .gap treeR110101110111000 treeR110101110111001
theorem certR11010111011100 : FourDim.run testAt boxR11010111011100 treeR11010111011100=true := by
  rw [treeR11010111011100,FourDim.run,Bool.and_eq_true]
  exact ⟨certR110101110111000,certR110101110111001⟩

def boxR11010111011101 : Region := ⟨⟨10,11,16⟩,⟨731,800,800⟩,⟨13,14,16⟩,⟨65,84,160⟩⟩
def treeR11010111011101 : Channel.Grid Route := (.split .arm (.split .prob (.leaf .k) (.split .gap (.leaf .half) (.split .mass (.split .arm (.split .gap (.leaf .half) (.split .prob (.split .mass (.split .mass (.leaf .low) (.leaf .k)) (.leaf .k)) (.leaf .low))) (.leaf .k)) (.leaf .k)))) (.leaf .k))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11010111011101 : FourDim.run testAt boxR11010111011101 treeR11010111011101=true := by
  decide +kernel

def boxR1101011101110 : Region := ⟨⟨10,11,16⟩,⟨731,800,800⟩,⟨6,7,8⟩,⟨65,84,160⟩⟩
def treeR1101011101110 : Channel.Grid Route := .split .mass treeR11010111011100 treeR11010111011101
theorem certR1101011101110 : FourDim.run testAt boxR1101011101110 treeR1101011101110=true := by
  rw [treeR1101011101110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11010111011100,certR11010111011101⟩

def boxR1101011101111 : Region := ⟨⟨11,12,16⟩,⟨731,800,800⟩,⟨6,7,8⟩,⟨65,84,160⟩⟩
def treeR1101011101111 : Channel.Grid Route := (.split .mass (.leaf .low) (.split .gap (.leaf .half) (.split .mass (.leaf .low) (.leaf .k))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1101011101111 : FourDim.run testAt boxR1101011101111 treeR1101011101111=true := by
  decide +kernel

def boxR110101110111 : Region := ⟨⟨5,6,8⟩,⟨731,800,800⟩,⟨6,7,8⟩,⟨65,84,160⟩⟩
def treeR110101110111 : Channel.Grid Route := .split .prob treeR1101011101110 treeR1101011101111
theorem certR110101110111 : FourDim.run testAt boxR110101110111 treeR110101110111=true := by
  rw [treeR110101110111,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1101011101110,certR1101011101111⟩

def boxR11010111011 : Region := ⟨⟨5,6,8⟩,⟨331,400,400⟩,⟨6,7,8⟩,⟨65,84,160⟩⟩
def treeR11010111011 : Channel.Grid Route := .split .arm treeR110101110110 treeR110101110111
theorem certR11010111011 : FourDim.run testAt boxR11010111011 treeR11010111011=true := by
  rw [treeR11010111011,FourDim.run,Bool.and_eq_true]
  exact ⟨certR110101110110,certR110101110111⟩

def boxR1101011101 : Region := ⟨⟨5,6,8⟩,⟨331,400,400⟩,⟨6,7,8⟩,⟨23,42,80⟩⟩
def treeR1101011101 : Channel.Grid Route := .split .gap treeR11010111010 treeR11010111011
theorem certR1101011101 : FourDim.run testAt boxR1101011101 treeR1101011101=true := by
  rw [treeR1101011101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11010111010,certR11010111011⟩

def boxR110101110 : Region := ⟨⟨2,3,4⟩,⟨331,400,400⟩,⟨6,7,8⟩,⟨23,42,80⟩⟩
def treeR110101110 : Channel.Grid Route := .split .prob treeR1101011100 treeR1101011101
theorem certR110101110 : FourDim.run testAt boxR110101110 treeR110101110=true := by
  rw [treeR110101110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1101011100,certR1101011101⟩

def boxR110101111 : Region := ⟨⟨2,3,4⟩,⟨331,400,400⟩,⟨7,8,8⟩,⟨23,42,80⟩⟩
def treeR110101111 : Channel.Grid Route := (.leaf .k)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR110101111 : FourDim.run testAt boxR110101111 treeR110101111=true := by
  decide +kernel

def boxR11010111 : Region := ⟨⟨2,3,4⟩,⟨331,400,400⟩,⟨3,4,4⟩,⟨23,42,80⟩⟩
def treeR11010111 : Channel.Grid Route := .split .mass treeR110101110 treeR110101111
theorem certR11010111 : FourDim.run testAt boxR11010111 treeR11010111=true := by
  rw [treeR11010111,FourDim.run,Bool.and_eq_true]
  exact ⟨certR110101110,certR110101111⟩

def boxR1101011 : Region := ⟨⟨2,3,4⟩,⟨131,200,200⟩,⟨3,4,4⟩,⟨23,42,80⟩⟩
def treeR1101011 : Channel.Grid Route := .split .arm treeR11010110 treeR11010111
theorem certR1101011 : FourDim.run testAt boxR1101011 treeR1101011=true := by
  rw [treeR1101011,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11010110,certR11010111⟩

def boxR110101 : Region := ⟨⟨2,3,4⟩,⟨131,200,200⟩,⟨3,4,4⟩,⟨2,21,40⟩⟩
def treeR110101 : Channel.Grid Route := .split .gap treeR1101010 treeR1101011
theorem certR110101 : FourDim.run testAt boxR110101 treeR110101=true := by
  rw [treeR110101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1101010,certR1101011⟩

def boxR11010 : Region := ⟨⟨2,3,4⟩,⟨131,200,200⟩,⟨1,2,2⟩,⟨2,21,40⟩⟩
def treeR11010 : Channel.Grid Route := .split .mass treeR110100 treeR110101
theorem certR11010 : FourDim.run testAt boxR11010 treeR11010=true := by
  rw [treeR11010,FourDim.run,Bool.and_eq_true]
  exact ⟨certR110100,certR110101⟩

def boxR11011 : Region := ⟨⟨3,4,4⟩,⟨131,200,200⟩,⟨1,2,2⟩,⟨2,21,40⟩⟩
def treeR11011 : Channel.Grid Route := (.split .mass (.leaf .low) (.split .gap (.leaf .sq) (.split .mass (.leaf .low) (.leaf .half))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11011 : FourDim.run testAt boxR11011 treeR11011=true := by
  decide +kernel

def boxR1101 : Region := ⟨⟨1,2,2⟩,⟨131,200,200⟩,⟨1,2,2⟩,⟨2,21,40⟩⟩
def treeR1101 : Channel.Grid Route := .split .prob treeR11010 treeR11011
theorem certR1101 : FourDim.run testAt boxR1101 treeR1101=true := by
  rw [treeR1101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11010,certR11011⟩

def boxR110 : Region := ⟨⟨1,2,2⟩,⟨31,100,100⟩,⟨1,2,2⟩,⟨2,21,40⟩⟩
def treeR110 : Channel.Grid Route := .split .arm treeR1100 treeR1101
theorem certR110 : FourDim.run testAt boxR110 treeR110=true := by
  rw [treeR110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1100,certR1101⟩

def boxR111000 : Region := ⟨⟨2,3,4⟩,⟨62,131,200⟩,⟨2,3,4⟩,⟨21,40,40⟩⟩
def treeR111000 : Channel.Grid Route := (.split .gap (.split .mass (.leaf .lowd) (.leaf .low)) (.split .gap (.split .prob (.leaf .lowd) (.split .mass (.split .mass (.leaf .top) (.leaf .lowd)) (.leaf .lowd))) (.leaf .top)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR111000 : FourDim.run testAt boxR111000 treeR111000=true := by
  decide +kernel

def boxR1110010 : Region := ⟨⟨2,3,4⟩,⟨62,131,200⟩,⟨3,4,4⟩,⟨42,61,80⟩⟩
def treeR1110010 : Channel.Grid Route := (.split .gap (.leaf .sq) (.split .arm (.split .mass (.leaf .low) (.leaf .sq)) (.split .prob (.split .mass (.leaf .low) (.leaf .k)) (.split .mass (.leaf .low) (.split .mass (.split .prob (.split .arm (.leaf .half) (.split .gap (.leaf .half) (.split .prob (.split .prob (.leaf .k) (.leaf .low)) (.leaf .low)))) (.leaf .low)) (.leaf .k))))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1110010 : FourDim.run testAt boxR1110010 treeR1110010=true := by
  decide +kernel

def boxR11100110 : Region := ⟨⟨2,3,4⟩,⟨124,193,400⟩,⟨3,4,4⟩,⟨61,80,80⟩⟩
def treeR11100110 : Channel.Grid Route := (.split .prob (.split .mass (.split .gap (.leaf .low) (.leaf .lowd)) (.leaf .k)) (.split .mass (.split .gap (.split .mass (.leaf .lowd) (.leaf .low)) (.leaf .lowd)) (.split .gap (.split .arm (.leaf .low) (.split .mass (.leaf .low) (.leaf .k))) (.split .mass (.leaf .lowd) (.split .arm (.split .prob (.leaf .k) (.split .mass (.leaf .lowd) (.leaf .k))) (.leaf .k))))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11100110 : FourDim.run testAt boxR11100110 treeR11100110=true := by
  decide +kernel

def boxR11100111 : Region := ⟨⟨2,3,4⟩,⟨193,262,400⟩,⟨3,4,4⟩,⟨61,80,80⟩⟩
def treeR11100111 : Channel.Grid Route := (.split .prob (.split .mass (.split .gap (.split .gap (.leaf .low) (.leaf .lowd)) (.leaf .lowd)) (.leaf .k)) (.split .mass (.split .gap (.split .gap (.leaf .low) (.leaf .lowd)) (.leaf .lowd)) (.split .mass (.split .gap (.split .arm (.leaf .low) (.split .gap (.leaf .low) (.split .prob (.split .gap (.leaf .low) (.leaf .lowd)) (.leaf .lowd)))) (.leaf .lowd)) (.leaf .k))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11100111 : FourDim.run testAt boxR11100111 treeR11100111=true := by
  decide +kernel

def boxR1110011 : Region := ⟨⟨2,3,4⟩,⟨62,131,200⟩,⟨3,4,4⟩,⟨61,80,80⟩⟩
def treeR1110011 : Channel.Grid Route := .split .arm treeR11100110 treeR11100111
theorem certR1110011 : FourDim.run testAt boxR1110011 treeR1110011=true := by
  rw [treeR1110011,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11100110,certR11100111⟩

def boxR111001 : Region := ⟨⟨2,3,4⟩,⟨62,131,200⟩,⟨3,4,4⟩,⟨21,40,40⟩⟩
def treeR111001 : Channel.Grid Route := .split .gap treeR1110010 treeR1110011
theorem certR111001 : FourDim.run testAt boxR111001 treeR111001=true := by
  rw [treeR111001,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1110010,certR1110011⟩

def boxR11100 : Region := ⟨⟨2,3,4⟩,⟨62,131,200⟩,⟨1,2,2⟩,⟨21,40,40⟩⟩
def treeR11100 : Channel.Grid Route := .split .mass treeR111000 treeR111001
theorem certR11100 : FourDim.run testAt boxR11100 treeR11100=true := by
  rw [treeR11100,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111000,certR111001⟩

def boxR111010 : Region := ⟨⟨3,4,4⟩,⟨62,131,200⟩,⟨2,3,4⟩,⟨21,40,40⟩⟩
def treeR111010 : Channel.Grid Route := (.split .prob (.split .gap (.leaf .lowd) (.split .gap (.split .mass (.split .arm (.split .arm (.split .prob (.split .mass (.leaf .tall) (.leaf .lowd)) (.leaf .tall)) (.leaf .tall)) (.leaf .tall)) (.leaf .lowd)) (.leaf .top))) (.leaf .tall))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR111010 : FourDim.run testAt boxR111010 treeR111010=true := by
  decide +kernel

def boxR1110110 : Region := ⟨⟨3,4,4⟩,⟨62,131,200⟩,⟨3,4,4⟩,⟨42,61,80⟩⟩
def treeR1110110 : Channel.Grid Route := (.leaf .low)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1110110 : FourDim.run testAt boxR1110110 treeR1110110=true := by
  decide +kernel

def boxR11101110 : Region := ⟨⟨3,4,4⟩,⟨124,193,400⟩,⟨3,4,4⟩,⟨61,80,80⟩⟩
def treeR11101110 : Channel.Grid Route := (.split .prob (.split .mass (.split .gap (.leaf .lowd) (.split .gap (.leaf .lowd) (.leaf .top))) (.split .gap (.leaf .low) (.leaf .lowd))) (.split .prob (.split .mass (.split .gap (.leaf .low) (.split .gap (.leaf .lowd) (.leaf .top))) (.leaf .lowd)) (.leaf .cheap)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11101110 : FourDim.run testAt boxR11101110 treeR11101110=true := by
  decide +kernel

def boxR11101111 : Region := ⟨⟨3,4,4⟩,⟨193,262,400⟩,⟨3,4,4⟩,⟨61,80,80⟩⟩
def treeR11101111 : Channel.Grid Route := (.split .prob (.split .mass (.split .gap (.leaf .lowd) (.split .gap (.leaf .lowd) (.leaf .top))) (.leaf .lowd)) (.split .prob (.split .mass (.split .gap (.leaf .low) (.split .gap (.leaf .lowd) (.leaf .top))) (.leaf .lowd)) (.leaf .cheap)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11101111 : FourDim.run testAt boxR11101111 treeR11101111=true := by
  decide +kernel

def boxR1110111 : Region := ⟨⟨3,4,4⟩,⟨62,131,200⟩,⟨3,4,4⟩,⟨61,80,80⟩⟩
def treeR1110111 : Channel.Grid Route := .split .arm treeR11101110 treeR11101111
theorem certR1110111 : FourDim.run testAt boxR1110111 treeR1110111=true := by
  rw [treeR1110111,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11101110,certR11101111⟩

def boxR111011 : Region := ⟨⟨3,4,4⟩,⟨62,131,200⟩,⟨3,4,4⟩,⟨21,40,40⟩⟩
def treeR111011 : Channel.Grid Route := .split .gap treeR1110110 treeR1110111
theorem certR111011 : FourDim.run testAt boxR111011 treeR111011=true := by
  rw [treeR111011,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1110110,certR1110111⟩

def boxR11101 : Region := ⟨⟨3,4,4⟩,⟨62,131,200⟩,⟨1,2,2⟩,⟨21,40,40⟩⟩
def treeR11101 : Channel.Grid Route := .split .mass treeR111010 treeR111011
theorem certR11101 : FourDim.run testAt boxR11101 treeR11101=true := by
  rw [treeR11101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111010,certR111011⟩

def boxR1110 : Region := ⟨⟨1,2,2⟩,⟨62,131,200⟩,⟨1,2,2⟩,⟨21,40,40⟩⟩
def treeR1110 : Channel.Grid Route := .split .prob treeR11100 treeR11101
theorem certR1110 : FourDim.run testAt boxR1110 treeR1110=true := by
  rw [treeR1110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11100,certR11101⟩

def boxR111100 : Region := ⟨⟨2,3,4⟩,⟨131,200,200⟩,⟨2,3,4⟩,⟨21,40,40⟩⟩
def treeR111100 : Channel.Grid Route := (.split .gap (.split .gap (.leaf .low) (.leaf .lowd)) (.split .gap (.split .prob (.leaf .lowd) (.split .mass (.split .mass (.leaf .top) (.leaf .lowd)) (.leaf .lowd))) (.leaf .top)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR111100 : FourDim.run testAt boxR111100 treeR111100=true := by
  decide +kernel

def boxR111101000 : Region := ⟨⟨4,5,8⟩,⟨262,331,400⟩,⟨3,4,4⟩,⟨42,61,80⟩⟩
def treeR111101000 : Channel.Grid Route := (.split .mass (.split .prob (.leaf .j) (.split .gap (.split .arm (.leaf .half) (.split .gap (.leaf .half) (.split .mass (.leaf .low) (.split .arm (.split .prob (.leaf .k) (.split .mass (.split .mass (.leaf .low) (.leaf .k)) (.leaf .k))) (.leaf .k))))) (.split .arm (.leaf .low) (.split .mass (.leaf .low) (.split .mass (.leaf .low) (.leaf .k)))))) (.leaf .k))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR111101000 : FourDim.run testAt boxR111101000 treeR111101000=true := by
  decide +kernel

def boxR1111010010000 : Region := ⟨⟨10,11,16⟩,⟨262,331,400⟩,⟨6,7,8⟩,⟨168,187,320⟩⟩
def treeR1111010010000 : Channel.Grid Route := (.leaf .half)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1111010010000 : FourDim.run testAt boxR1111010010000 treeR1111010010000=true := by
  decide +kernel

def boxR11110100100010 : Region := ⟨⟨10,11,16⟩,⟨262,331,400⟩,⟨12,13,16⟩,⟨187,206,320⟩⟩
def treeR11110100100010 : Channel.Grid Route := (.leaf .low)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11110100100010 : FourDim.run testAt boxR11110100100010 treeR11110100100010=true := by
  decide +kernel

def boxR11110100100011 : Region := ⟨⟨10,11,16⟩,⟨262,331,400⟩,⟨13,14,16⟩,⟨187,206,320⟩⟩
def treeR11110100100011 : Channel.Grid Route := (.split .arm (.leaf .half) (.split .prob (.split .arm (.split .mass (.leaf .low) (.split .gap (.leaf .half) (.split .arm (.leaf .half) (.split .prob (.leaf .k) (.leaf .low))))) (.split .mass (.split .gap (.split .gap (.leaf .half) (.leaf .low)) (.leaf .low)) (.split .prob (.leaf .k) (.split .mass (.split .gap (.split .gap (.leaf .half) (.leaf .low)) (.leaf .low)) (.leaf .k))))) (.leaf .low)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11110100100011 : FourDim.run testAt boxR11110100100011 treeR11110100100011=true := by
  decide +kernel

def boxR1111010010001 : Region := ⟨⟨10,11,16⟩,⟨262,331,400⟩,⟨6,7,8⟩,⟨187,206,320⟩⟩
def treeR1111010010001 : Channel.Grid Route := .split .mass treeR11110100100010 treeR11110100100011
theorem certR1111010010001 : FourDim.run testAt boxR1111010010001 treeR1111010010001=true := by
  rw [treeR1111010010001,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11110100100010,certR11110100100011⟩

def boxR111101001000 : Region := ⟨⟨10,11,16⟩,⟨262,331,400⟩,⟨6,7,8⟩,⟨84,103,160⟩⟩
def treeR111101001000 : Channel.Grid Route := .split .gap treeR1111010010000 treeR1111010010001
theorem certR111101001000 : FourDim.run testAt boxR111101001000 treeR111101001000=true := by
  rw [treeR111101001000,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111010010000,certR1111010010001⟩

def boxR111101001001 : Region := ⟨⟨10,11,16⟩,⟨262,331,400⟩,⟨6,7,8⟩,⟨103,122,160⟩⟩
def treeR111101001001 : Channel.Grid Route := (.split .arm (.leaf .low) (.split .mass (.leaf .low) (.split .gap (.split .arm (.leaf .low) (.split .prob (.split .mass (.leaf .low) (.split .prob (.leaf .k) (.leaf .low))) (.leaf .low))) (.leaf .low))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR111101001001 : FourDim.run testAt boxR111101001001 treeR111101001001=true := by
  decide +kernel

def boxR11110100100 : Region := ⟨⟨10,11,16⟩,⟨262,331,400⟩,⟨6,7,8⟩,⟨42,61,80⟩⟩
def treeR11110100100 : Channel.Grid Route := .split .gap treeR111101001000 treeR111101001001
theorem certR11110100100 : FourDim.run testAt boxR11110100100 treeR11110100100=true := by
  rw [treeR11110100100,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111101001000,certR111101001001⟩

def boxR11110100101 : Region := ⟨⟨11,12,16⟩,⟨262,331,400⟩,⟨6,7,8⟩,⟨42,61,80⟩⟩
def treeR11110100101 : Channel.Grid Route := (.leaf .low)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11110100101 : FourDim.run testAt boxR11110100101 treeR11110100101=true := by
  decide +kernel

def boxR1111010010 : Region := ⟨⟨5,6,8⟩,⟨262,331,400⟩,⟨6,7,8⟩,⟨42,61,80⟩⟩
def treeR1111010010 : Channel.Grid Route := .split .prob treeR11110100100 treeR11110100101
theorem certR1111010010 : FourDim.run testAt boxR1111010010 treeR1111010010=true := by
  rw [treeR1111010010,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11110100100,certR11110100101⟩

def boxR11110100110 : Region := ⟨⟨5,6,8⟩,⟨262,331,400⟩,⟨14,15,16⟩,⟨42,61,80⟩⟩
def treeR11110100110 : Channel.Grid Route := (.split .mass (.split .prob (.split .gap (.split .arm (.leaf .half) (.split .gap (.leaf .half) (.split .arm (.split .prob (.leaf .k) (.split .gap (.leaf .half) (.split .mass (.leaf .low) (.leaf .k)))) (.leaf .k)))) (.split .prob (.split .arm (.split .gap (.split .arm (.split .arm (.leaf .half) (.leaf .k)) (.leaf .k)) (.leaf .low)) (.leaf .k)) (.leaf .low))) (.leaf .low)) (.leaf .k))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11110100110 : FourDim.run testAt boxR11110100110 treeR11110100110=true := by
  decide +kernel

def boxR11110100111 : Region := ⟨⟨5,6,8⟩,⟨262,331,400⟩,⟨15,16,16⟩,⟨42,61,80⟩⟩
def treeR11110100111 : Channel.Grid Route := (.leaf .k)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11110100111 : FourDim.run testAt boxR11110100111 treeR11110100111=true := by
  decide +kernel

def boxR1111010011 : Region := ⟨⟨5,6,8⟩,⟨262,331,400⟩,⟨7,8,8⟩,⟨42,61,80⟩⟩
def treeR1111010011 : Channel.Grid Route := .split .mass treeR11110100110 treeR11110100111
theorem certR1111010011 : FourDim.run testAt boxR1111010011 treeR1111010011=true := by
  rw [treeR1111010011,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11110100110,certR11110100111⟩

def boxR111101001 : Region := ⟨⟨5,6,8⟩,⟨262,331,400⟩,⟨3,4,4⟩,⟨42,61,80⟩⟩
def treeR111101001 : Channel.Grid Route := .split .mass treeR1111010010 treeR1111010011
theorem certR111101001 : FourDim.run testAt boxR111101001 treeR111101001=true := by
  rw [treeR111101001,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111010010,certR1111010011⟩

def boxR11110100 : Region := ⟨⟨2,3,4⟩,⟨262,331,400⟩,⟨3,4,4⟩,⟨42,61,80⟩⟩
def treeR11110100 : Channel.Grid Route := .split .prob treeR111101000 treeR111101001
theorem certR11110100 : FourDim.run testAt boxR11110100 treeR11110100=true := by
  rw [treeR11110100,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111101000,certR111101001⟩

def boxR1111010100 : Region := ⟨⟨4,5,8⟩,⟨331,400,400⟩,⟨6,7,8⟩,⟨42,61,80⟩⟩
def treeR1111010100 : Channel.Grid Route := (.split .prob (.leaf .j) (.split .mass (.split .prob (.leaf .k) (.split .gap (.split .mass (.leaf .low) (.split .arm (.split .gap (.split .prob (.leaf .k) (.split .arm (.split .gap (.leaf .half) (.leaf .low)) (.split .mass (.split .prob (.leaf .k) (.leaf .low)) (.leaf .k)))) (.leaf .low)) (.leaf .k))) (.split .gap (.leaf .low) (.leaf .lowd)))) (.leaf .k)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1111010100 : FourDim.run testAt boxR1111010100 treeR1111010100=true := by
  decide +kernel

def boxR11110101010000 : Region := ⟨⟨10,11,16⟩,⟨662,731,800⟩,⟨12,13,16⟩,⟨84,103,160⟩⟩
def treeR11110101010000 : Channel.Grid Route := (.split .gap (.split .prob (.split .mass (.leaf .low) (.split .gap (.split .arm (.leaf .half) (.split .prob (.split .mass (.leaf .low) (.split .mass (.leaf .low) (.split .prob (.leaf .k) (.split .arm (.leaf .low) (.split .prob (.leaf .k) (.leaf .low)))))) (.leaf .low))) (.leaf .low))) (.leaf .low)) (.leaf .low))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11110101010000 : FourDim.run testAt boxR11110101010000 treeR11110101010000=true := by
  decide +kernel

def boxR1111010101000100 : Region := ⟨⟨10,11,16⟩,⟨1324,1393,1600⟩,⟨13,14,16⟩,⟨168,187,320⟩⟩
def treeR1111010101000100 : Channel.Grid Route := (.split .gap (.leaf .half) (.split .prob (.split .mass (.split .arm (.leaf .half) (.split .prob (.split .mass (.split .prob (.leaf .k) (.leaf .low)) (.leaf .k)) (.split .mass (.leaf .low) (.split .gap (.split .arm (.leaf .half) (.split .prob (.leaf .k) (.leaf .low))) (.leaf .low))))) (.leaf .k)) (.split .mass (.leaf .low) (.split .mass (.leaf .low) (.leaf .k)))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1111010101000100 : FourDim.run testAt boxR1111010101000100 treeR1111010101000100=true := by
  decide +kernel

def boxR1111010101000101000 : Region := ⟨⟨20,21,32⟩,⟨1393,1462,1600⟩,⟨26,27,32⟩,⟨336,355,640⟩⟩
def treeR1111010101000101000 : Channel.Grid Route := (.split .arm (.split .gap (.leaf .half) (.split .arm (.leaf .half) (.split .prob (.leaf .k) (.split .mass (.leaf .low) (.leaf .k))))) (.split .prob (.leaf .k) (.split .mass (.split .prob (.split .mass (.leaf .low) (.leaf .k)) (.leaf .low)) (.leaf .k))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1111010101000101000 : FourDim.run testAt boxR1111010101000101000 treeR1111010101000101000=true := by
  decide +kernel

def boxR1111010101000101001 : Region := ⟨⟨20,21,32⟩,⟨1393,1462,1600⟩,⟨26,27,32⟩,⟨355,374,640⟩⟩
def treeR1111010101000101001 : Channel.Grid Route := (.split .arm (.split .prob (.split .mass (.split .prob (.leaf .k) (.leaf .low)) (.leaf .k)) (.split .mass (.leaf .low) (.split .prob (.leaf .k) (.leaf .low)))) (.split .prob (.leaf .k) (.split .mass (.leaf .low) (.leaf .k))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1111010101000101001 : FourDim.run testAt boxR1111010101000101001 treeR1111010101000101001=true := by
  decide +kernel

def boxR111101010100010100 : Region := ⟨⟨20,21,32⟩,⟨1393,1462,1600⟩,⟨26,27,32⟩,⟨168,187,320⟩⟩
def treeR111101010100010100 : Channel.Grid Route := .split .gap treeR1111010101000101000 treeR1111010101000101001
theorem certR111101010100010100 : FourDim.run testAt boxR111101010100010100 treeR111101010100010100=true := by
  rw [treeR111101010100010100,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111010101000101000,certR1111010101000101001⟩

def boxR111101010100010101 : Region := ⟨⟨21,22,32⟩,⟨1393,1462,1600⟩,⟨26,27,32⟩,⟨168,187,320⟩⟩
def treeR111101010100010101 : Channel.Grid Route := (.split .gap (.split .prob (.split .mass (.leaf .low) (.split .arm (.split .mass (.leaf .low) (.leaf .half)) (.leaf .k))) (.leaf .low)) (.leaf .low))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR111101010100010101 : FourDim.run testAt boxR111101010100010101 treeR111101010100010101=true := by
  decide +kernel

def boxR11110101010001010 : Region := ⟨⟨10,11,16⟩,⟨1393,1462,1600⟩,⟨26,27,32⟩,⟨168,187,320⟩⟩
def treeR11110101010001010 : Channel.Grid Route := .split .prob treeR111101010100010100 treeR111101010100010101
theorem certR11110101010001010 : FourDim.run testAt boxR11110101010001010 treeR11110101010001010=true := by
  rw [treeR11110101010001010,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111101010100010100,certR111101010100010101⟩

def boxR11110101010001011 : Region := ⟨⟨10,11,16⟩,⟨1393,1462,1600⟩,⟨27,28,32⟩,⟨168,187,320⟩⟩
def treeR11110101010001011 : Channel.Grid Route := (.leaf .k)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11110101010001011 : FourDim.run testAt boxR11110101010001011 treeR11110101010001011=true := by
  decide +kernel

def boxR1111010101000101 : Region := ⟨⟨10,11,16⟩,⟨1393,1462,1600⟩,⟨13,14,16⟩,⟨168,187,320⟩⟩
def treeR1111010101000101 : Channel.Grid Route := .split .mass treeR11110101010001010 treeR11110101010001011
theorem certR1111010101000101 : FourDim.run testAt boxR1111010101000101 treeR1111010101000101=true := by
  rw [treeR1111010101000101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11110101010001010,certR11110101010001011⟩

def boxR111101010100010 : Region := ⟨⟨10,11,16⟩,⟨662,731,800⟩,⟨13,14,16⟩,⟨168,187,320⟩⟩
def treeR111101010100010 : Channel.Grid Route := .split .arm treeR1111010101000100 treeR1111010101000101
theorem certR111101010100010 : FourDim.run testAt boxR111101010100010 treeR111101010100010=true := by
  rw [treeR111101010100010,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111010101000100,certR1111010101000101⟩

def boxR111101010100011 : Region := ⟨⟨10,11,16⟩,⟨662,731,800⟩,⟨13,14,16⟩,⟨187,206,320⟩⟩
def treeR111101010100011 : Channel.Grid Route := (.split .arm (.split .prob (.split .mass (.split .gap (.split .prob (.split .mass (.leaf .low) (.leaf .k)) (.leaf .low)) (.leaf .low)) (.leaf .k)) (.leaf .low)) (.split .mass (.split .prob (.split .gap (.split .prob (.split .mass (.leaf .low) (.leaf .k)) (.leaf .low)) (.leaf .low)) (.leaf .low)) (.leaf .k)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR111101010100011 : FourDim.run testAt boxR111101010100011 treeR111101010100011=true := by
  decide +kernel

def boxR11110101010001 : Region := ⟨⟨10,11,16⟩,⟨662,731,800⟩,⟨13,14,16⟩,⟨84,103,160⟩⟩
def treeR11110101010001 : Channel.Grid Route := .split .gap treeR111101010100010 treeR111101010100011
theorem certR11110101010001 : FourDim.run testAt boxR11110101010001 treeR11110101010001=true := by
  rw [treeR11110101010001,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111101010100010,certR111101010100011⟩

def boxR1111010101000 : Region := ⟨⟨10,11,16⟩,⟨662,731,800⟩,⟨6,7,8⟩,⟨84,103,160⟩⟩
def treeR1111010101000 : Channel.Grid Route := .split .mass treeR11110101010000 treeR11110101010001
theorem certR1111010101000 : FourDim.run testAt boxR1111010101000 treeR1111010101000=true := by
  rw [treeR1111010101000,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11110101010000,certR11110101010001⟩

def boxR1111010101001 : Region := ⟨⟨10,11,16⟩,⟨731,800,800⟩,⟨6,7,8⟩,⟨84,103,160⟩⟩
def treeR1111010101001 : Channel.Grid Route := (.split .mass (.split .gap (.split .prob (.split .mass (.leaf .low) (.split .arm (.split .gap (.split .prob (.split .mass (.leaf .low) (.leaf .k)) (.leaf .low)) (.leaf .low)) (.leaf .k))) (.leaf .low)) (.leaf .low)) (.split .arm (.split .prob (.leaf .k) (.split .mass (.split .mass (.leaf .low) (.leaf .k)) (.leaf .k))) (.leaf .k)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1111010101001 : FourDim.run testAt boxR1111010101001 treeR1111010101001=true := by
  decide +kernel

def boxR111101010100 : Region := ⟨⟨10,11,16⟩,⟨331,400,400⟩,⟨6,7,8⟩,⟨84,103,160⟩⟩
def treeR111101010100 : Channel.Grid Route := .split .arm treeR1111010101000 treeR1111010101001
theorem certR111101010100 : FourDim.run testAt boxR111101010100 treeR111101010100=true := by
  rw [treeR111101010100,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111010101000,certR1111010101001⟩

def boxR1111010101010 : Region := ⟨⟨10,11,16⟩,⟨662,731,800⟩,⟨6,7,8⟩,⟨103,122,160⟩⟩
def treeR1111010101010 : Channel.Grid Route := (.split .mass (.leaf .low) (.split .gap (.split .prob (.split .mass (.leaf .low) (.leaf .k)) (.leaf .low)) (.split .arm (.split .prob (.split .mass (.leaf .low) (.leaf .k)) (.leaf .low)) (.split .mass (.split .gap (.leaf .low) (.leaf .lowd)) (.leaf .k)))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1111010101010 : FourDim.run testAt boxR1111010101010 treeR1111010101010=true := by
  decide +kernel

def boxR1111010101011 : Region := ⟨⟨10,11,16⟩,⟨731,800,800⟩,⟨6,7,8⟩,⟨103,122,160⟩⟩
def treeR1111010101011 : Channel.Grid Route := (.split .mass (.split .gap (.leaf .low) (.leaf .lowd)) (.split .arm (.split .prob (.leaf .k) (.split .gap (.leaf .low) (.split .mass (.leaf .lowd) (.leaf .k)))) (.leaf .k)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1111010101011 : FourDim.run testAt boxR1111010101011 treeR1111010101011=true := by
  decide +kernel

def boxR111101010101 : Region := ⟨⟨10,11,16⟩,⟨331,400,400⟩,⟨6,7,8⟩,⟨103,122,160⟩⟩
def treeR111101010101 : Channel.Grid Route := .split .arm treeR1111010101010 treeR1111010101011
theorem certR111101010101 : FourDim.run testAt boxR111101010101 treeR111101010101=true := by
  rw [treeR111101010101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111010101010,certR1111010101011⟩

def boxR11110101010 : Region := ⟨⟨10,11,16⟩,⟨331,400,400⟩,⟨6,7,8⟩,⟨42,61,80⟩⟩
def treeR11110101010 : Channel.Grid Route := .split .gap treeR111101010100 treeR111101010101
theorem certR11110101010 : FourDim.run testAt boxR11110101010 treeR11110101010=true := by
  rw [treeR11110101010,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111101010100,certR111101010101⟩

def boxR11110101011 : Region := ⟨⟨11,12,16⟩,⟨331,400,400⟩,⟨6,7,8⟩,⟨42,61,80⟩⟩
def treeR11110101011 : Channel.Grid Route := (.leaf .low)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11110101011 : FourDim.run testAt boxR11110101011 treeR11110101011=true := by
  decide +kernel

def boxR1111010101 : Region := ⟨⟨5,6,8⟩,⟨331,400,400⟩,⟨6,7,8⟩,⟨42,61,80⟩⟩
def treeR1111010101 : Channel.Grid Route := .split .prob treeR11110101010 treeR11110101011
theorem certR1111010101 : FourDim.run testAt boxR1111010101 treeR1111010101=true := by
  rw [treeR1111010101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11110101010,certR11110101011⟩

def boxR111101010 : Region := ⟨⟨2,3,4⟩,⟨331,400,400⟩,⟨6,7,8⟩,⟨42,61,80⟩⟩
def treeR111101010 : Channel.Grid Route := .split .prob treeR1111010100 treeR1111010101
theorem certR111101010 : FourDim.run testAt boxR111101010 treeR111101010=true := by
  rw [treeR111101010,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111010100,certR1111010101⟩

def boxR111101011 : Region := ⟨⟨2,3,4⟩,⟨331,400,400⟩,⟨7,8,8⟩,⟨42,61,80⟩⟩
def treeR111101011 : Channel.Grid Route := (.leaf .k)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR111101011 : FourDim.run testAt boxR111101011 treeR111101011=true := by
  decide +kernel

def boxR11110101 : Region := ⟨⟨2,3,4⟩,⟨331,400,400⟩,⟨3,4,4⟩,⟨42,61,80⟩⟩
def treeR11110101 : Channel.Grid Route := .split .mass treeR111101010 treeR111101011
theorem certR11110101 : FourDim.run testAt boxR11110101 treeR11110101=true := by
  rw [treeR11110101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111101010,certR111101011⟩

def boxR1111010 : Region := ⟨⟨2,3,4⟩,⟨131,200,200⟩,⟨3,4,4⟩,⟨42,61,80⟩⟩
def treeR1111010 : Channel.Grid Route := .split .arm treeR11110100 treeR11110101
theorem certR1111010 : FourDim.run testAt boxR1111010 treeR1111010=true := by
  rw [treeR1111010,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11110100,certR11110101⟩

def boxR111101100 : Region := ⟨⟨4,5,8⟩,⟨262,331,400⟩,⟨3,4,4⟩,⟨61,80,80⟩⟩
def treeR111101100 : Channel.Grid Route := (.split .mass (.split .gap (.split .prob (.leaf .j) (.split .mass (.leaf .lowd) (.split .mass (.leaf .lowd) (.leaf .k)))) (.leaf .lowd)) (.leaf .k))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR111101100 : FourDim.run testAt boxR111101100 treeR111101100=true := by
  decide +kernel

def boxR1111011010 : Region := ⟨⟨5,6,8⟩,⟨262,331,400⟩,⟨6,7,8⟩,⟨61,80,80⟩⟩
def treeR1111011010 : Channel.Grid Route := (.split .gap (.split .prob (.split .mass (.leaf .lowd) (.split .gap (.split .arm (.leaf .low) (.split .prob (.split .gap (.leaf .low) (.leaf .lowd)) (.leaf .lowd))) (.leaf .lowd))) (.leaf .lowd)) (.leaf .lowd))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1111011010 : FourDim.run testAt boxR1111011010 treeR1111011010=true := by
  decide +kernel

def boxR1111011011 : Region := ⟨⟨5,6,8⟩,⟨262,331,400⟩,⟨7,8,8⟩,⟨61,80,80⟩⟩
def treeR1111011011 : Channel.Grid Route := (.split .mass (.split .gap (.split .mass (.split .gap (.split .prob (.split .arm (.leaf .low) (.split .arm (.split .prob (.leaf .k) (.split .gap (.leaf .low) (.split .mass (.leaf .lowd) (.leaf .k)))) (.leaf .k))) (.leaf .low)) (.leaf .lowd)) (.leaf .k)) (.leaf .lowd)) (.leaf .k))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR1111011011 : FourDim.run testAt boxR1111011011 treeR1111011011=true := by
  decide +kernel

def boxR111101101 : Region := ⟨⟨5,6,8⟩,⟨262,331,400⟩,⟨3,4,4⟩,⟨61,80,80⟩⟩
def treeR111101101 : Channel.Grid Route := .split .mass treeR1111011010 treeR1111011011
theorem certR111101101 : FourDim.run testAt boxR111101101 treeR111101101=true := by
  rw [treeR111101101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111011010,certR1111011011⟩

def boxR11110110 : Region := ⟨⟨2,3,4⟩,⟨262,331,400⟩,⟨3,4,4⟩,⟨61,80,80⟩⟩
def treeR11110110 : Channel.Grid Route := .split .prob treeR111101100 treeR111101101
theorem certR11110110 : FourDim.run testAt boxR11110110 treeR11110110=true := by
  rw [treeR11110110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111101100,certR111101101⟩

def boxR11110111 : Region := ⟨⟨2,3,4⟩,⟨331,400,400⟩,⟨3,4,4⟩,⟨61,80,80⟩⟩
def treeR11110111 : Channel.Grid Route := (.split .mass (.split .gap (.split .mass (.leaf .lowd) (.split .prob (.leaf .k) (.split .prob (.split .gap (.split .prob (.split .mass (.leaf .lowd) (.leaf .k)) (.leaf .lowd)) (.leaf .lowd)) (.leaf .lowd)))) (.leaf .lowd)) (.leaf .k))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11110111 : FourDim.run testAt boxR11110111 treeR11110111=true := by
  decide +kernel

def boxR1111011 : Region := ⟨⟨2,3,4⟩,⟨131,200,200⟩,⟨3,4,4⟩,⟨61,80,80⟩⟩
def treeR1111011 : Channel.Grid Route := .split .arm treeR11110110 treeR11110111
theorem certR1111011 : FourDim.run testAt boxR1111011 treeR1111011=true := by
  rw [treeR1111011,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11110110,certR11110111⟩

def boxR111101 : Region := ⟨⟨2,3,4⟩,⟨131,200,200⟩,⟨3,4,4⟩,⟨21,40,40⟩⟩
def treeR111101 : Channel.Grid Route := .split .gap treeR1111010 treeR1111011
theorem certR111101 : FourDim.run testAt boxR111101 treeR111101=true := by
  rw [treeR111101,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1111010,certR1111011⟩

def boxR11110 : Region := ⟨⟨2,3,4⟩,⟨131,200,200⟩,⟨1,2,2⟩,⟨21,40,40⟩⟩
def treeR11110 : Channel.Grid Route := .split .mass treeR111100 treeR111101
theorem certR11110 : FourDim.run testAt boxR11110 treeR11110=true := by
  rw [treeR11110,FourDim.run,Bool.and_eq_true]
  exact ⟨certR111100,certR111101⟩

def boxR11111 : Region := ⟨⟨3,4,4⟩,⟨131,200,200⟩,⟨1,2,2⟩,⟨21,40,40⟩⟩
def treeR11111 : Channel.Grid Route := (.split .mass (.split .prob (.split .gap (.leaf .lowd) (.split .mass (.leaf .tall) (.split .gap (.leaf .lowd) (.leaf .top)))) (.leaf .cheap)) (.split .gap (.leaf .low) (.split .prob (.leaf .lowd) (.split .arm (.split .mass (.leaf .cheap) (.split .prob (.leaf .lowd) (.leaf .cheap))) (.leaf .cheap)))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certR11111 : FourDim.run testAt boxR11111 treeR11111=true := by
  decide +kernel

def boxR1111 : Region := ⟨⟨1,2,2⟩,⟨131,200,200⟩,⟨1,2,2⟩,⟨21,40,40⟩⟩
def treeR1111 : Channel.Grid Route := .split .prob treeR11110 treeR11111
theorem certR1111 : FourDim.run testAt boxR1111 treeR1111=true := by
  rw [treeR1111,FourDim.run,Bool.and_eq_true]
  exact ⟨certR11110,certR11111⟩

def boxR111 : Region := ⟨⟨1,2,2⟩,⟨31,100,100⟩,⟨1,2,2⟩,⟨21,40,40⟩⟩
def treeR111 : Channel.Grid Route := .split .arm treeR1110 treeR1111
theorem certR111 : FourDim.run testAt boxR111 treeR111=true := by
  rw [treeR111,FourDim.run,Bool.and_eq_true]
  exact ⟨certR1110,certR1111⟩

def boxR11 : Region := ⟨⟨1,2,2⟩,⟨31,100,100⟩,⟨1,2,2⟩,⟨1,20,20⟩⟩
def treeR11 : Channel.Grid Route := .split .gap treeR110 treeR111
theorem certR11 : FourDim.run testAt boxR11 treeR11=true := by
  rw [treeR11,FourDim.run,Bool.and_eq_true]
  exact ⟨certR110,certR111⟩

def boxR1 : Region := ⟨⟨1,2,2⟩,⟨31,100,100⟩,⟨0,1,1⟩,⟨1,20,20⟩⟩
def treeR1 : Channel.Grid Route := .split .mass treeR10 treeR11
theorem certR1 : FourDim.run testAt boxR1 treeR1=true := by
  rw [treeR1,FourDim.run,Bool.and_eq_true]
  exact ⟨certR10,certR11⟩

def boxR : Region := ⟨⟨0,1,1⟩,⟨31,100,100⟩,⟨0,1,1⟩,⟨1,20,20⟩⟩
def treeR : Channel.Grid Route := .split .prob treeR0 treeR1
theorem certR : FourDim.run testAt boxR treeR=true := by
  rw [treeR,FourDim.run,Bool.and_eq_true]
  exact ⟨certR0,certR1⟩

def boxS0 : Region := ⟨⟨0,1,2⟩,⟨31,100,100⟩,⟨0,1,1⟩,⟨0,1,20⟩⟩
def treeS0 : Channel.Grid Route := (.split .prob (.leaf .cheap) (.split .mass (.split .arm (.split .mass (.leaf .cheap) (.leaf .small)) (.leaf .cheap)) (.split .arm (.leaf .small) (.split .arm (.leaf .small) (.leaf .j)))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certS0 : FourDim.run testAt boxS0 treeS0=true := by
  decide +kernel

def boxS10 : Region := ⟨⟨1,2,2⟩,⟨31,100,100⟩,⟨0,1,2⟩,⟨0,1,20⟩⟩
def treeS10 : Channel.Grid Route := (.split .mass (.leaf .cheap) (.split .arm (.leaf .small) (.split .prob (.split .arm (.leaf .small) (.leaf .cheap)) (.leaf .cheap))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certS10 : FourDim.run testAt boxS10 treeS10=true := by
  decide +kernel

def boxS110 : Region := ⟨⟨1,2,2⟩,⟨62,131,200⟩,⟨1,2,2⟩,⟨0,1,20⟩⟩
def treeS110 : Channel.Grid Route := (.leaf .small)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certS110 : FourDim.run testAt boxS110 treeS110=true := by
  decide +kernel

def boxS1110 : Region := ⟨⟨1,2,2⟩,⟨262,331,400⟩,⟨1,2,2⟩,⟨0,1,20⟩⟩
def treeS1110 : Channel.Grid Route := (.leaf .small)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certS1110 : FourDim.run testAt boxS1110 treeS1110=true := by
  decide +kernel

def boxS11110 : Region := ⟨⟨1,2,2⟩,⟨662,731,800⟩,⟨1,2,2⟩,⟨0,1,20⟩⟩
def treeS11110 : Channel.Grid Route := (.leaf .small)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certS11110 : FourDim.run testAt boxS11110 treeS11110=true := by
  decide +kernel

def boxS111110 : Region := ⟨⟨1,2,2⟩,⟨1462,1531,1600⟩,⟨1,2,2⟩,⟨0,1,20⟩⟩
def treeS111110 : Channel.Grid Route := (.leaf .small)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certS111110 : FourDim.run testAt boxS111110 treeS111110=true := by
  decide +kernel

def boxS1111110 : Region := ⟨⟨1,2,2⟩,⟨3062,3131,3200⟩,⟨1,2,2⟩,⟨0,1,20⟩⟩
def treeS1111110 : Channel.Grid Route := (.leaf .small)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certS1111110 : FourDim.run testAt boxS1111110 treeS1111110=true := by
  decide +kernel

def boxS11111110 : Region := ⟨⟨1,2,2⟩,⟨6262,6331,6400⟩,⟨1,2,2⟩,⟨0,1,20⟩⟩
def treeS11111110 : Channel.Grid Route := (.leaf .small)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certS11111110 : FourDim.run testAt boxS11111110 treeS11111110=true := by
  decide +kernel

def boxS111111110 : Region := ⟨⟨1,2,2⟩,⟨12662,12731,12800⟩,⟨1,2,2⟩,⟨0,1,20⟩⟩
def treeS111111110 : Channel.Grid Route := (.leaf .small)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certS111111110 : FourDim.run testAt boxS111111110 treeS111111110=true := by
  decide +kernel

def boxS1111111110000 : Region := ⟨⟨8,9,16⟩,⟨12731,12800,12800⟩,⟨2,3,4⟩,⟨0,1,20⟩⟩
def treeS1111111110000 : Channel.Grid Route := (.leaf .j)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certS1111111110000 : FourDim.run testAt boxS1111111110000 treeS1111111110000=true := by
  decide +kernel

def boxS11111111100010 : Region := ⟨⟨9,10,16⟩,⟨12731,12800,12800⟩,⟨4,5,8⟩,⟨0,1,20⟩⟩
def treeS11111111100010 : Channel.Grid Route := (.split .mass (.leaf .cheap) (.split .prob (.leaf .j) (.split .mass (.leaf .cheap) (.split .prob (.leaf .j) (.split .mass (.leaf .cheap) (.split .prob (.split .prob (.split .prob (.leaf .j) (.leaf .near)) (.leaf .near)) (.leaf .near)))))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certS11111111100010 : FourDim.run testAt boxS11111111100010 treeS11111111100010=true := by
  decide +kernel

def boxS11111111100011 : Region := ⟨⟨9,10,16⟩,⟨12731,12800,12800⟩,⟨5,6,8⟩,⟨0,1,20⟩⟩
def treeS11111111100011 : Channel.Grid Route := (.split .mass (.split .prob (.leaf .j) (.split .prob (.leaf .j) (.split .mass (.split .mass (.split .prob (.leaf .tilt) (.split .mass (.leaf .near) (.split .prob (.leaf .tilt) (.split .mass (.leaf .near) (.leaf .tilt))))) (.leaf .tilt)) (.leaf .tilt)))) (.leaf .j))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certS11111111100011 : FourDim.run testAt boxS11111111100011 treeS11111111100011=true := by
  decide +kernel

def boxS1111111110001 : Region := ⟨⟨9,10,16⟩,⟨12731,12800,12800⟩,⟨2,3,4⟩,⟨0,1,20⟩⟩
def treeS1111111110001 : Channel.Grid Route := .split .mass treeS11111111100010 treeS11111111100011
theorem certS1111111110001 : FourDim.run testAt boxS1111111110001 treeS1111111110001=true := by
  rw [treeS1111111110001,FourDim.run,Bool.and_eq_true]
  exact ⟨certS11111111100010,certS11111111100011⟩

def boxS111111111000 : Region := ⟨⟨4,5,8⟩,⟨12731,12800,12800⟩,⟨2,3,4⟩,⟨0,1,20⟩⟩
def treeS111111111000 : Channel.Grid Route := .split .prob treeS1111111110000 treeS1111111110001
theorem certS111111111000 : FourDim.run testAt boxS111111111000 treeS111111111000=true := by
  rw [treeS111111111000,FourDim.run,Bool.and_eq_true]
  exact ⟨certS1111111110000,certS1111111110001⟩

def boxS1111111110010 : Region := ⟨⟨5,6,8⟩,⟨12731,12800,12800⟩,⟨4,5,8⟩,⟨0,1,20⟩⟩
def treeS1111111110010 : Channel.Grid Route := (.split .prob (.split .mass (.leaf .cheap) (.split .prob (.split .mass (.leaf .cheap) (.split .mass (.leaf .cheap) (.leaf .near))) (.leaf .cheap))) (.leaf .cheap))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certS1111111110010 : FourDim.run testAt boxS1111111110010 treeS1111111110010=true := by
  decide +kernel

def boxS1111111110011000000 : Region := ⟨⟨40,41,64⟩,⟨12731,12800,12800⟩,⟨40,41,64⟩,⟨0,1,20⟩⟩
def treeS1111111110011000000 : Channel.Grid Route := (.leaf .near)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certS1111111110011000000 : FourDim.run testAt boxS1111111110011000000 treeS1111111110011000000=true := by
  decide +kernel

def boxS11111111100110000010 : Region := ⟨⟨80,81,128⟩,⟨12731,12800,12800⟩,⟨41,42,64⟩,⟨0,1,20⟩⟩
def treeS11111111100110000010 : Channel.Grid Route := (.split .mass (.split .prob (.split .mass (.split .arm (.split .arm (.leaf .small) (.leaf .tilt)) (.leaf .tilt)) (.leaf .tilt)) (.split .mass (.leaf .near) (.split .arm (.split .arm (.leaf .small) (.leaf .tilt)) (.leaf .tilt)))) (.leaf .tilt))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certS11111111100110000010 : FourDim.run testAt boxS11111111100110000010 treeS11111111100110000010=true := by
  decide +kernel

def boxS11111111100110000011 : Region := ⟨⟨81,82,128⟩,⟨12731,12800,12800⟩,⟨41,42,64⟩,⟨0,1,20⟩⟩
def treeS11111111100110000011 : Channel.Grid Route := (.split .mass (.leaf .near) (.split .prob (.split .mass (.split .arm (.split .arm (.leaf .small) (.split .arm (.leaf .small) (.leaf .tilt))) (.leaf .tilt)) (.leaf .tilt)) (.split .mass (.leaf .near) (.split .arm (.split .arm (.leaf .small) (.split .prob (.leaf .tilt) (.split .mass (.leaf .near) (.leaf .tilt)))) (.leaf .tilt)))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certS11111111100110000011 : FourDim.run testAt boxS11111111100110000011 treeS11111111100110000011=true := by
  decide +kernel

def boxS1111111110011000001 : Region := ⟨⟨40,41,64⟩,⟨12731,12800,12800⟩,⟨41,42,64⟩,⟨0,1,20⟩⟩
def treeS1111111110011000001 : Channel.Grid Route := .split .prob treeS11111111100110000010 treeS11111111100110000011
theorem certS1111111110011000001 : FourDim.run testAt boxS1111111110011000001 treeS1111111110011000001=true := by
  rw [treeS1111111110011000001,FourDim.run,Bool.and_eq_true]
  exact ⟨certS11111111100110000010,certS11111111100110000011⟩

def boxS111111111001100000 : Region := ⟨⟨40,41,64⟩,⟨12731,12800,12800⟩,⟨20,21,32⟩,⟨0,1,20⟩⟩
def treeS111111111001100000 : Channel.Grid Route := .split .mass treeS1111111110011000000 treeS1111111110011000001
theorem certS111111111001100000 : FourDim.run testAt boxS111111111001100000 treeS111111111001100000=true := by
  rw [treeS111111111001100000,FourDim.run,Bool.and_eq_true]
  exact ⟨certS1111111110011000000,certS1111111110011000001⟩

def boxS111111111001100001 : Region := ⟨⟨41,42,64⟩,⟨12731,12800,12800⟩,⟨20,21,32⟩,⟨0,1,20⟩⟩
def treeS111111111001100001 : Channel.Grid Route := (.leaf .near)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certS111111111001100001 : FourDim.run testAt boxS111111111001100001 treeS111111111001100001=true := by
  decide +kernel

def boxS11111111100110000 : Region := ⟨⟨20,21,32⟩,⟨12731,12800,12800⟩,⟨20,21,32⟩,⟨0,1,20⟩⟩
def treeS11111111100110000 : Channel.Grid Route := .split .prob treeS111111111001100000 treeS111111111001100001
theorem certS11111111100110000 : FourDim.run testAt boxS11111111100110000 treeS11111111100110000=true := by
  rw [treeS11111111100110000,FourDim.run,Bool.and_eq_true]
  exact ⟨certS111111111001100000,certS111111111001100001⟩

def boxS1111111110011000100 : Region := ⟨⟨40,41,64⟩,⟨12731,12800,12800⟩,⟨42,43,64⟩,⟨0,1,20⟩⟩
def treeS1111111110011000100 : Channel.Grid Route := (.split .prob (.leaf .tilt) (.split .mass (.split .prob (.leaf .tilt) (.split .mass (.split .arm (.split .arm (.leaf .small) (.leaf .tilt)) (.leaf .tilt)) (.leaf .tilt))) (.leaf .tilt)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certS1111111110011000100 : FourDim.run testAt boxS1111111110011000100 treeS1111111110011000100=true := by
  decide +kernel

def boxS1111111110011000101 : Region := ⟨⟨41,42,64⟩,⟨12731,12800,12800⟩,⟨42,43,64⟩,⟨0,1,20⟩⟩
def treeS1111111110011000101 : Channel.Grid Route := (.split .prob (.split .mass (.split .prob (.split .arm (.split .arm (.leaf .small) (.split .arm (.leaf .small) (.leaf .tilt))) (.leaf .tilt)) (.split .mass (.leaf .near) (.split .arm (.split .prob (.split .arm (.leaf .small) (.leaf .tilt)) (.leaf .small)) (.leaf .tilt)))) (.leaf .tilt)) (.split .mass (.leaf .near) (.split .arm (.leaf .small) (.leaf .tilt))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certS1111111110011000101 : FourDim.run testAt boxS1111111110011000101 treeS1111111110011000101=true := by
  decide +kernel

def boxS111111111001100010 : Region := ⟨⟨20,21,32⟩,⟨12731,12800,12800⟩,⟨42,43,64⟩,⟨0,1,20⟩⟩
def treeS111111111001100010 : Channel.Grid Route := .split .prob treeS1111111110011000100 treeS1111111110011000101
theorem certS111111111001100010 : FourDim.run testAt boxS111111111001100010 treeS111111111001100010=true := by
  rw [treeS111111111001100010,FourDim.run,Bool.and_eq_true]
  exact ⟨certS1111111110011000100,certS1111111110011000101⟩

def boxS111111111001100011 : Region := ⟨⟨20,21,32⟩,⟨12731,12800,12800⟩,⟨43,44,64⟩,⟨0,1,20⟩⟩
def treeS111111111001100011 : Channel.Grid Route := (.leaf .tilt)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certS111111111001100011 : FourDim.run testAt boxS111111111001100011 treeS111111111001100011=true := by
  decide +kernel

def boxS11111111100110001 : Region := ⟨⟨20,21,32⟩,⟨12731,12800,12800⟩,⟨21,22,32⟩,⟨0,1,20⟩⟩
def treeS11111111100110001 : Channel.Grid Route := .split .mass treeS111111111001100010 treeS111111111001100011
theorem certS11111111100110001 : FourDim.run testAt boxS11111111100110001 treeS11111111100110001=true := by
  rw [treeS11111111100110001,FourDim.run,Bool.and_eq_true]
  exact ⟨certS111111111001100010,certS111111111001100011⟩

def boxS1111111110011000 : Region := ⟨⟨20,21,32⟩,⟨12731,12800,12800⟩,⟨10,11,16⟩,⟨0,1,20⟩⟩
def treeS1111111110011000 : Channel.Grid Route := .split .mass treeS11111111100110000 treeS11111111100110001
theorem certS1111111110011000 : FourDim.run testAt boxS1111111110011000 treeS1111111110011000=true := by
  rw [treeS1111111110011000,FourDim.run,Bool.and_eq_true]
  exact ⟨certS11111111100110000,certS11111111100110001⟩

def boxS1111111110011001 : Region := ⟨⟨21,22,32⟩,⟨12731,12800,12800⟩,⟨10,11,16⟩,⟨0,1,20⟩⟩
def treeS1111111110011001 : Channel.Grid Route := (.split .prob (.split .mass (.split .prob (.leaf .near) (.leaf .cheap)) (.split .arm (.leaf .small) (.split .prob (.split .mass (.leaf .near) (.leaf .tilt)) (.leaf .j)))) (.leaf .j))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certS1111111110011001 : FourDim.run testAt boxS1111111110011001 treeS1111111110011001=true := by
  decide +kernel

def boxS111111111001100 : Region := ⟨⟨10,11,16⟩,⟨12731,12800,12800⟩,⟨10,11,16⟩,⟨0,1,20⟩⟩
def treeS111111111001100 : Channel.Grid Route := .split .prob treeS1111111110011000 treeS1111111110011001
theorem certS111111111001100 : FourDim.run testAt boxS111111111001100 treeS111111111001100=true := by
  rw [treeS111111111001100,FourDim.run,Bool.and_eq_true]
  exact ⟨certS1111111110011000,certS1111111110011001⟩

def boxS111111111001101 : Region := ⟨⟨10,11,16⟩,⟨12731,12800,12800⟩,⟨11,12,16⟩,⟨0,1,20⟩⟩
def treeS111111111001101 : Channel.Grid Route := (.split .prob (.split .mass (.leaf .tilt) (.split .arm (.leaf .small) (.leaf .j))) (.split .prob (.leaf .tilt) (.leaf .j)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certS111111111001101 : FourDim.run testAt boxS111111111001101 treeS111111111001101=true := by
  decide +kernel

def boxS11111111100110 : Region := ⟨⟨10,11,16⟩,⟨12731,12800,12800⟩,⟨5,6,8⟩,⟨0,1,20⟩⟩
def treeS11111111100110 : Channel.Grid Route := .split .mass treeS111111111001100 treeS111111111001101
theorem certS11111111100110 : FourDim.run testAt boxS11111111100110 treeS11111111100110=true := by
  rw [treeS11111111100110,FourDim.run,Bool.and_eq_true]
  exact ⟨certS111111111001100,certS111111111001101⟩

def boxS11111111100111 : Region := ⟨⟨11,12,16⟩,⟨12731,12800,12800⟩,⟨5,6,8⟩,⟨0,1,20⟩⟩
def treeS11111111100111 : Channel.Grid Route := (.leaf .j)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certS11111111100111 : FourDim.run testAt boxS11111111100111 treeS11111111100111=true := by
  decide +kernel

def boxS1111111110011 : Region := ⟨⟨5,6,8⟩,⟨12731,12800,12800⟩,⟨5,6,8⟩,⟨0,1,20⟩⟩
def treeS1111111110011 : Channel.Grid Route := .split .prob treeS11111111100110 treeS11111111100111
theorem certS1111111110011 : FourDim.run testAt boxS1111111110011 treeS1111111110011=true := by
  rw [treeS1111111110011,FourDim.run,Bool.and_eq_true]
  exact ⟨certS11111111100110,certS11111111100111⟩

def boxS111111111001 : Region := ⟨⟨5,6,8⟩,⟨12731,12800,12800⟩,⟨2,3,4⟩,⟨0,1,20⟩⟩
def treeS111111111001 : Channel.Grid Route := .split .mass treeS1111111110010 treeS1111111110011
theorem certS111111111001 : FourDim.run testAt boxS111111111001 treeS111111111001=true := by
  rw [treeS111111111001,FourDim.run,Bool.and_eq_true]
  exact ⟨certS1111111110010,certS1111111110011⟩

def boxS11111111100 : Region := ⟨⟨2,3,4⟩,⟨12731,12800,12800⟩,⟨2,3,4⟩,⟨0,1,20⟩⟩
def treeS11111111100 : Channel.Grid Route := .split .prob treeS111111111000 treeS111111111001
theorem certS11111111100 : FourDim.run testAt boxS11111111100 treeS11111111100=true := by
  rw [treeS11111111100,FourDim.run,Bool.and_eq_true]
  exact ⟨certS111111111000,certS111111111001⟩

def boxS11111111101 : Region := ⟨⟨2,3,4⟩,⟨12731,12800,12800⟩,⟨3,4,4⟩,⟨0,1,20⟩⟩
def treeS11111111101 : Channel.Grid Route := (.split .prob (.leaf .k) (.leaf .k))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certS11111111101 : FourDim.run testAt boxS11111111101 treeS11111111101=true := by
  decide +kernel

def boxS1111111110 : Region := ⟨⟨2,3,4⟩,⟨12731,12800,12800⟩,⟨1,2,2⟩,⟨0,1,20⟩⟩
def treeS1111111110 : Channel.Grid Route := .split .mass treeS11111111100 treeS11111111101
theorem certS1111111110 : FourDim.run testAt boxS1111111110 treeS1111111110=true := by
  rw [treeS1111111110,FourDim.run,Bool.and_eq_true]
  exact ⟨certS11111111100,certS11111111101⟩

def boxS1111111111 : Region := ⟨⟨3,4,4⟩,⟨12731,12800,12800⟩,⟨1,2,2⟩,⟨0,1,20⟩⟩
def treeS1111111111 : Channel.Grid Route := (.split .mass (.leaf .cheap) (.split .prob (.leaf .j) (.leaf .cheap)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certS1111111111 : FourDim.run testAt boxS1111111111 treeS1111111111=true := by
  decide +kernel

def boxS111111111 : Region := ⟨⟨1,2,2⟩,⟨12731,12800,12800⟩,⟨1,2,2⟩,⟨0,1,20⟩⟩
def treeS111111111 : Channel.Grid Route := .split .prob treeS1111111110 treeS1111111111
theorem certS111111111 : FourDim.run testAt boxS111111111 treeS111111111=true := by
  rw [treeS111111111,FourDim.run,Bool.and_eq_true]
  exact ⟨certS1111111110,certS1111111111⟩

def boxS11111111 : Region := ⟨⟨1,2,2⟩,⟨6331,6400,6400⟩,⟨1,2,2⟩,⟨0,1,20⟩⟩
def treeS11111111 : Channel.Grid Route := .split .arm treeS111111110 treeS111111111
theorem certS11111111 : FourDim.run testAt boxS11111111 treeS11111111=true := by
  rw [treeS11111111,FourDim.run,Bool.and_eq_true]
  exact ⟨certS111111110,certS111111111⟩

def boxS1111111 : Region := ⟨⟨1,2,2⟩,⟨3131,3200,3200⟩,⟨1,2,2⟩,⟨0,1,20⟩⟩
def treeS1111111 : Channel.Grid Route := .split .arm treeS11111110 treeS11111111
theorem certS1111111 : FourDim.run testAt boxS1111111 treeS1111111=true := by
  rw [treeS1111111,FourDim.run,Bool.and_eq_true]
  exact ⟨certS11111110,certS11111111⟩

def boxS111111 : Region := ⟨⟨1,2,2⟩,⟨1531,1600,1600⟩,⟨1,2,2⟩,⟨0,1,20⟩⟩
def treeS111111 : Channel.Grid Route := .split .arm treeS1111110 treeS1111111
theorem certS111111 : FourDim.run testAt boxS111111 treeS111111=true := by
  rw [treeS111111,FourDim.run,Bool.and_eq_true]
  exact ⟨certS1111110,certS1111111⟩

def boxS11111 : Region := ⟨⟨1,2,2⟩,⟨731,800,800⟩,⟨1,2,2⟩,⟨0,1,20⟩⟩
def treeS11111 : Channel.Grid Route := .split .arm treeS111110 treeS111111
theorem certS11111 : FourDim.run testAt boxS11111 treeS11111=true := by
  rw [treeS11111,FourDim.run,Bool.and_eq_true]
  exact ⟨certS111110,certS111111⟩

def boxS1111 : Region := ⟨⟨1,2,2⟩,⟨331,400,400⟩,⟨1,2,2⟩,⟨0,1,20⟩⟩
def treeS1111 : Channel.Grid Route := .split .arm treeS11110 treeS11111
theorem certS1111 : FourDim.run testAt boxS1111 treeS1111=true := by
  rw [treeS1111,FourDim.run,Bool.and_eq_true]
  exact ⟨certS11110,certS11111⟩

def boxS111 : Region := ⟨⟨1,2,2⟩,⟨131,200,200⟩,⟨1,2,2⟩,⟨0,1,20⟩⟩
def treeS111 : Channel.Grid Route := .split .arm treeS1110 treeS1111
theorem certS111 : FourDim.run testAt boxS111 treeS111=true := by
  rw [treeS111,FourDim.run,Bool.and_eq_true]
  exact ⟨certS1110,certS1111⟩

def boxS11 : Region := ⟨⟨1,2,2⟩,⟨31,100,100⟩,⟨1,2,2⟩,⟨0,1,20⟩⟩
def treeS11 : Channel.Grid Route := .split .arm treeS110 treeS111
theorem certS11 : FourDim.run testAt boxS11 treeS11=true := by
  rw [treeS11,FourDim.run,Bool.and_eq_true]
  exact ⟨certS110,certS111⟩

def boxS1 : Region := ⟨⟨1,2,2⟩,⟨31,100,100⟩,⟨0,1,1⟩,⟨0,1,20⟩⟩
def treeS1 : Channel.Grid Route := .split .mass treeS10 treeS11
theorem certS1 : FourDim.run testAt boxS1 treeS1=true := by
  rw [treeS1,FourDim.run,Bool.and_eq_true]
  exact ⟨certS10,certS11⟩

def boxS : Region := ⟨⟨0,1,1⟩,⟨31,100,100⟩,⟨0,1,1⟩,⟨0,1,20⟩⟩
def treeS : Channel.Grid Route := .split .prob treeS0 treeS1
theorem certS : FourDim.run testAt boxS treeS=true := by
  rw [treeS,FourDim.run,Bool.and_eq_true]
  exact ⟨certS0,certS1⟩

lemma sound {B : Region} {t s u q : ℝ} {i : Route}
    (hp : Law.on B ⟨t,s,u,q⟩) (ht : testAt B i=true) : Hit t s u q i := by
  have aux (key : Route) (hj : Law.test 540 B (pol left middle right extra key)=true) :
      0≤scalar t s u q key := by rw [←eval_scalar];exact Law.nonneg hp hj
  constructor
  · simp only [testAt,Bool.and_eq_true] at ht
    exact aux i ht.1
  cases i <;> simp only [testAt,Bool.and_eq_true,Bool.false_eq_true,and_false] at ht <;>
    first | trivial | exact ht.elim | exact aux _ ht.2 | skip
  · obtain ⟨_,⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := ht
    exact ⟨⟨⟨⟨⟨aux _ a,aux _ b⟩,aux _ c⟩,aux _ d⟩,aux _ e⟩,aux _ f⟩
  obtain ⟨_,⟨⟨a,b⟩,c⟩,d⟩ := ht
  exact ⟨⟨⟨aux _ a,aux _ b⟩,aux _ c⟩,aux _ d⟩

theorem options {t s u q : ℝ} (ht : t∈Set.Ioo (0:ℝ) 1) (hs : s∈Set.Ioc (31/100:ℝ) 1)
    (hu : u∈Set.Ioc (0:ℝ) 1) (hq : q∈Set.Ioc (0:ℝ) 1) :
    ∃ i, Hit t s u q i := by
  rcases le_or_gt q (1/20) with h|h
  · have hp : Law.on boxS ⟨t,s,u,q⟩ := by
      norm_num [Law.on,boxS,Petal.Segment.inside]
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;>
        linarith only [ht.1,ht.2,hs.1,hs.2,hu.1,hu.2,hq.1,h]
    obtain ⟨_,i,hb,he⟩ := FourDim.cover hp certS
    exact ⟨i,sound hb he⟩
  have hp : Law.on boxR ⟨t,s,u,q⟩ := by
    norm_num [Law.on,boxR,Petal.Segment.inside]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;>
      linarith only [ht.1,ht.2,hs.1,hs.2,hu.1,hu.2,hq.2,h]
  obtain ⟨_,i,hb,he⟩ := FourDim.cover hp certR
  exact ⟨i,sound hb he⟩

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Odds
