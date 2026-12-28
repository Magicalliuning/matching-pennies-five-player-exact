import BandResult
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Extreme
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
open Cubes Cubes.Law
noncomputable section

inductive Side where
  | small | linear

def shape (x z : Law) (i : Side) :=
  let f := 1-z^4
  let s := z+z^2+z^3+z^4
  let g := (8*x*((1-x)*(10000-9700*x)+9*x)*f)^2
  let a := x*(100*(1-x)+3*f)
  let d := (100*(1-x)+3*x)*f-3*x*s
  match i with
  | .small => 6190^2-g
  | .linear => 2*6190^2*d-a*(g+6190^2)

def all : Region := ⟨⟨0,1,1⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩
def check (B : Region) (i : Side) := Law.test 256 B (shape left (1-middle) i)
def tree : Channel.Grid Side := (.split .prob (.split .arm (.split .prob (.split .arm (.split .prob (.leaf .small) (.split .arm (.leaf .small) (.leaf .linear))) (.leaf .linear)) (.split .arm (.split .prob (.split .arm (.leaf .small) (.leaf .linear)) (.split .arm (.leaf .small) (.split .prob (.leaf .linear) (.split .arm (.split .prob (.split .arm (.leaf .small) (.leaf .linear)) (.leaf .small)) (.leaf .linear))))) (.leaf .linear))) (.split .prob (.leaf .linear) (.split .arm (.split .prob (.leaf .linear) (.leaf .linear)) (.split .prob (.leaf .linear) (.leaf .linear))))) (.split .arm (.split .prob (.split .arm (.split .prob (.split .arm (.leaf .small) (.split .prob (.split .arm (.leaf .small) (.leaf .linear)) (.leaf .small))) (.leaf .small)) (.leaf .linear)) (.leaf .small)) (.split .prob (.leaf .linear) (.leaf .small))))

set_option maxHeartbeats 4000000 in
theorem cert : Channel.runGrid check all tree=true := by decide +kernel

def G (x : ℝ) := 8*x*((1-x)*(10000-9700*x)+9*x)
def term (x z : ℝ) := (G x*(1-z^4))^2
def top (x z : ℝ) := x*(100*(1-x)+3*(1-z^4))
def bot (x z : ℝ) := (100*(1-x)+3*x)*(1-z^4)-3*x*Petal.rad z
def delta (x : ℝ) := 3*x/(100*(1-x))

variable {x z a K : ℝ}
lemma choice (hx : x ∈ Set.Ioo (0:ℝ) 1) (hz : z∈Set.Icc (0:ℝ) 1) :
    term x z ≤ 6190^2 ∨ top x z*(term x z+6190^2) ≤ 2*6190^2*bot x z := by
  rcases hz.2.eq_or_lt with h|h
  · left; rw [h];norm_num [term]
  have hp : Law.on all ⟨x,1-z,1⟩ := by
    norm_num [Law.on,all,Petal.Segment.inside]
    refine ⟨⟨hx.1,hx.2.le⟩,h,?_⟩; linarith only [hz.1]
  obtain ⟨B,i,hb,hc⟩ := Channel.cover hp cert
  have hu := Law.nonneg hb hc
  cases i
  · left
    simp only [shape,Law.minus,Law.power,eval,Nat.cast_one,Nat.cast_ofNat,sub_sub_cancel] at hu
    exact sub_nonneg.mp hu
  right
  simp only [shape,Law.minus,Law.power,eval,Nat.cast_one,Nat.cast_ofNat,sub_sub_cancel] at hu
  exact sub_nonneg.mp hu

lemma scalar (hx : x ∈ Set.Ioo (0:ℝ) 1) (hz : z∈Set.Icc (0:ℝ) 1)
    (ha : a∈Set.Icc (0:ℝ) 1)
    (hb : a*(1-z^4)≤x+delta x*Petal.fee a z) :
    (G x)^2*(a*(1-z^4))^2 ≤ Petal.up 0 a*6190^2 := by
  have hc : a*bot x z≤top x z := by
    have hp : 0<100*(1-x) := mul_pos (by norm_num) (sub_pos.mpr hx.2)
    unfold delta at hb
    rw [div_mul_eq_mul_div,←sub_le_iff_le_add',le_div_iff₀ hp] at hb
    unfold bot top
    unfold Petal.fee at hb
    linarith only [hb]
  have hh : a*(term x z+6190^2) ≤ 2*6190^2 := by
    rcases choice hx hz with h|h
    · linarith only [mul_le_mul_of_nonneg_left h ha.1,ha.2]
    rcases le_or_gt (term x z) (6190^2) with he|he
    · linarith only [mul_le_mul_of_nonneg_left he ha.1,ha.2]
    have hv : 0<top x z := mul_pos hx.1
      (by linarith only [hx.2,pow_le_one₀ hz.1 hz.2 (n:=4)])
    have hu : 0<term x z+6190^2 := by linarith only [he]
    have hd : 0<bot x z := pos_of_mul_pos_right ((mul_pos hv hu).trans_le h) (by norm_num)
    apply le_of_mul_le_mul_left _ hd
    linarith only [mul_le_mul_of_nonneg_right hc hu.le,h]
  unfold term at hh
  unfold Petal.up
  rw [zero_mul,sub_zero,div_one]
  linarith only [mul_le_mul_of_nonneg_left hh ha.1]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Extreme
