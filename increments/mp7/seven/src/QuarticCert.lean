import MajorityCount
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Quartic
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Four
noncomputable section
open Cubes Cubes.Law

def cost (p m : ℝ) := 256*(1-p)^4*m^2*((1-m)^2+p^4*m*(2-m))
def side (p m : Law) (b : Bool) :=
  if b then 1-256*(1-p)^4*m^2*((1-m)^2+p^4*m*(2-m))
  else 805-1000*16*(1-p)^2*m^2*((1-m)^2+p^2*m*(2-m))

def box : Region := ⟨⟨289,500,1000⟩,⟨729,1000,1000⟩,⟨0,1,1⟩⟩
def testLeaf (B : Region) (b : Bool) := Law.test 360 B (side left middle b)
def tree : Channel.Grid Bool := (.split .arm (.leaf false) (.split .arm (.split .arm (.split .prob (.leaf false) (.split .prob (.split .prob (.leaf false) (.split .arm (.leaf false) (.split .arm (.split .prob (.leaf false) (.split .prob (.split .arm (.leaf false) (.leaf true)) (.leaf true))) (.leaf true)))) (.split .prob (.split .arm (.split .arm (.leaf false) (.split .prob (.split .arm (.leaf false) (.split .arm (.leaf false) (.leaf true))) (.leaf true))) (.leaf true)) (.leaf true)))) (.leaf true)) (.leaf true)))

set_option maxHeartbeats 3000000 in
theorem verified : Channel.runGrid testLeaf box tree=true := by decide +kernel

variable {p m a c : ℝ}
lemma region (hp : p∈Set.Icc (29/100:ℝ) (1/2)) (hm : m∈Set.Icc (73/100:ℝ) 1)
    (hh : 161/200<Phi p m) : cost p m≤1 := by
  have hn : Law.on box ⟨p,m,1⟩ := by
    norm_num [Law.on,box,Petal.Segment.inside]
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [hp.1,hp.2,hm.1,hm.2]
  obtain ⟨B,b,hb,hc⟩ := Channel.cover hn verified
  have he := Law.nonneg hb hc
  cases b <;> simp only [side,Law.minus,Law.power,Law.eval,Nat.cast_one,Nat.cast_ofNat,
    Bool.false_eq_true,↓reduceIte] at he
  · unfold Phi at hh
    linarith only [he,hh]
  exact sub_nonneg.mp he

def fourth (p a m : ℝ) := a^2+p^4*m*(2*a+m)

lemma chord {q : ℝ} (hp : p∈Set.Icc (0:ℝ) (1/2)) (hq : q=1-p)
    (hm : m∈Set.Icc (73/100:ℝ) 1) (ha : 0≤a) (hc : 0≤c) (hs : a+m+c=1) :
    256*fourth p a m*fourth q c m ≤ cost p m := by
  have h1 : p^4≤q^4 := pow_le_pow_left₀ hp.1 (by linarith only [hq,hp.2]) 4
  have h2 : 0<m := lt_of_lt_of_le (by norm_num) hm.1
  have h3 : 1/8 ≤ p^4+q^4 := by
    rw [hq]
    linarith only [sq_nonneg (p-1/2),pow_nonneg (sq_nonneg (p-1/2)) 2]
  have h4 : 4*p^4*q^4≤1/64 := by
    have ht : 0≤p*q := mul_nonneg hp.1 (by linarith only [hq,hp.2])
    have hu : p*q≤1/4 := by rw [hq];linarith only [sq_nonneg (2*p-1)]
    linarith only [pow_le_pow_left₀ ht hu 4,(mul_pow p q 4).le,(mul_pow p q 4).ge]
  have hw : 0≤m^2*(p^4+q^4-4*p^4*q^4)-2*m*(a*q^4+c*p^4)-a*c := by
    have h5 : 0≤(m-2*(a+c)) := by linarith only [hs,hm.1]
    have h6 : a*q^4+c*p^4+c/16 ≤ (a+c)*(p^4+q^4) := by
      linarith only [mul_nonneg ha (pow_nonneg hp.1 4),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2)
          (show 1/2≤q by linarith only [hq,hp.2]) 4) hc]
    have h7 : a*c-9/100*c≤(9/100)^2 := by
      linarith only [sq_nonneg (c-9/100),mul_le_mul_of_nonneg_right
        (show a+c≤27/100 by linarith only [hs,hm.1]) hc]
    have he : 0≤m*(m-2*(a+c))/8-m^2/64-a*c+2*m*(c/16) := by
      have h8 : (m-2*(a+c))/8-m/64≥(19/100)/8-(73/100)/64 := by linarith only [hs,hm.1]
      linarith only [mul_le_mul hm.1 h8 (by norm_num) h2.le,h7,hc,mul_le_mul_of_nonneg_right hm.1 hc]
    linarith only [he,mul_le_mul_of_nonneg_left h3 (mul_nonneg h2.le h5),
      mul_le_mul_of_nonneg_left h4 (sq_nonneg m),mul_le_mul_of_nonneg_left h6 h2.le]
  have e : cost p m-256*fourth p a m*fourth q c m =
      256*a*c*(m^2*(p^4+q^4-4*p^4*q^4)-2*m*(a*q^4+c*p^4)-a*c)+
        256*c*(a+c)*m^2*(q^4-p^4) := by
    unfold cost fourth
    rw [←hq,show 1-m=a+c by linarith only [hs],show 2-m=2*(a+c)+m by linarith only [hs]]
    ring
  rw [←sub_nonneg,e]
  exact add_nonneg (mul_nonneg (by positivity) hw)
    (mul_nonneg (by positivity) (sub_nonneg.mpr h1))

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Quartic
