import Offer
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.PricePair
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {s : Bool} {F G : Kernel}
  {u v a b c A B D q f g K M C z : ℝ}

def premium (A B : ℝ) (F G : Kernel) : Kernel := fun z => A+B*pair F G z
def rebate (a b c : ℝ) (F G : Kernel) : Kernel :=
  fun z => after a b c (F z) (G z)

lemma pro (H : Validity A B a b c C u) (hu : u∈Set.Icc (0:ℝ) 1)
    (hf : ∀ z, F z=0 ∨ F z=1) (hg : ∀ z, G z=0 ∨ G z=1)
    (he : avg p (pair F G)=u^2) :
    Envelope p (premium A B F G) ((up A B u)^2) := by
  intro Z hZ
  have hz (z : Roll) :
      0≤pair (premium A B F G) Z z ∧ pair (premium A B F G) Z z≤(A+B)*Z z ∧
      pair (premium A B F G) Z z≤A*Z z+B*pair F G z := by
    have hv := hZ z
    dsimp only [premium,pair]
    rcases hf z with h|h <;> rcases hg z with g|g <;> rw [h,g] <;>
      refine ⟨?_,?_,?_⟩ <;> linarith only [mul_nonneg H.pos hv.1,mul_nonneg H.rise hv.1,
        mul_le_of_le_one_right H.rise hv.2]
  apply bright H hu (Soft.avg_unit p hZ) (avg_nonneg (fun z => (hz z).1) _)
  · rw [←avg_left]
    exact avg_mono _ fun z => (hz z).2.1
  rw [←he,←avg_law]
  exact avg_mono _ fun z => (hz z).2.2

lemma anti (H : Validity A B a b c C u) (hu : u∈Set.Icc (0:ℝ) 1)
    (hf : ∀ z, F z=0 ∨ F z=1) (hg : ∀ z, G z=0 ∨ G z=1)
    (hi : avg p (pair F G)=avg p F*avg p G) (he : u^2=avg p F*avg p G)
    (hv : 0<up A B u) :
    Envelope p (rebate a b c F G) ((C/up A B u)^2) := by
  intro Z hZ
  have hz (z : Roll) :
      0≤pair (rebate a b c F G) Z z ∧ pair (rebate a b c F G) Z z≤a*Z z ∧
      pair (rebate a b c F G) Z z ≤ b*Z z+(a-b)*((1-F z)*(1-G z)) ∧
      pair (rebate a b c F G) Z z ≤ c*Z z+(b-c)*(1-pair F G z)+(a-b)*((1-F z)*(1-G z)) := by
    have ht := hZ z
    have h1 := mul_nonneg (sub_nonneg.mpr H.ab) (sub_nonneg.mpr ht.2)
    have h2 := mul_nonneg (sub_nonneg.mpr H.bc) (sub_nonneg.mpr ht.2)
    dsimp only [pair,rebate,after]
    rcases hf z with h|h <;> rcases hg z with g|g <;> rw [h,g] <;>
      refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h1,h2,mul_nonneg H.nn ht.1,
        mul_le_mul_of_nonneg_right H.ab ht.1,mul_le_mul_of_nonneg_right H.bc ht.1,H.ab,H.bc]
  apply dark H hu (Soft.avg_unit p (binary_unit hf)) (Soft.avg_unit p (binary_unit hg))
    he hv (Soft.avg_unit p hZ) (avg_nonneg (fun z => (hz z).1) p)
  · rw [←avg_left]
    exact avg_mono _ fun z => (hz z).2.1
  · rw [←complement p hi,←avg_law]
    exact avg_mono _ fun z => (hz z).2.2.1
  rw [←complement p hi,←hi,←avg_compl,←avg_law,←avg_left,←avg_add]
  exact avg_mono _ fun z => (hz z).2.2.2

lemma plus_val (t : Tab) (p : Bias) (s : Bool) (r : Triangle) (A B : ℝ) (F G : Kernel) :
    Soft.pay t p s r.teamᶜ (premium A B F G) =
      A*avg p (raw t s r.teamᶜ)+B*head t p s r.teamᶜ F G := by
  have he (z : Roll) : premium A B F G z*raw t s r.teamᶜ z=
      A*raw t s r.teamᶜ z+B*(pair F G z*raw t s r.teamᶜ z) := by unfold premium;ring
  unfold Soft.pay
  rw [funext he,avg_law];rfl

def due (a b c A H K J : ℝ) := a*A-(a-b)*(H+K)+(a-2*b+c)*J

lemma minus_val (t : Tab) (p : Bias) (s : Bool) (r : Triangle) (a b c : ℝ) (F G : Kernel) :
    Soft.pay t p (!s) r.teamᶜ (rebate a b c F G) =
      due a b c (back t p s r.teamᶜ) (crossPay t p s r.teamᶜ F)
        (crossPay t p s r.teamᶜ G) (crossPay t p s r.teamᶜ (pair F G)) := by
  let Z := raw t (!s) r.teamᶜ
  have he (z : Roll) : rebate a b c F G z*Z z=
      a*Z z-(a-b)*(F z*Z z+G z*Z z)+(a-2*b+c)*(pair F G z*Z z) := by
    unfold rebate after pair;ring
  change avg p (fun z => rebate a b c F G z*Z z)=_
  rw [funext he,avg_add,avg_sub,avg_left,avg_left,avg_left,avg_add];rfl


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.PricePair
