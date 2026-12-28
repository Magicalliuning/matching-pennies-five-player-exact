import SoloChord
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {p : Bias} {F G : Kernel} {a b u v x y z : ℝ}

def mix (a b : ℝ) (F G : Kernel) : Kernel :=
  fun z => budget a b (1-F z) (1-G z)

lemma mix_point (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b≤a)
    (hx : x=0 ∨ x=1) (hy : y=0 ∨ y=1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    let w := budget a b (1-x) (1-y)*z
    0 ≤ w ∧ w ≤ (1+a)*(1+b)*z ∧
    w ≤ (1+a)*z+(1+a)*b*((1-x)*(1-y)) ∧
    w ≤ (1+b)*z+((a-b)*(1-x)+(1+a)*b*((1-x)*(1-y))) ∧
    w ≤ z+(budget a b (1-x) (1-y)-1) := by
  have h0 := hz.1
  have h1 := hz.2
  have hd := sub_nonneg.mpr hab
  have hq := sub_nonneg.mpr h1
  have ht := mul_nonneg ha hb
  unfold budget
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    dsimp only <;> refine ⟨?_,?_,?_,?_,?_⟩ <;>
    linarith only [h0,ha,hb,ht,mul_nonneg ha h0,mul_nonneg hb h0,mul_nonneg ht h0,
      mul_nonneg hd h0,mul_nonneg hd hq,mul_nonneg hb hq,mul_nonneg ha hq,mul_nonneg ht hq]

lemma complement (p : Bias) (hi : avg p (pair F G)=avg p F*avg p G) :
    avg p (fun z => (1-F z)*(1-G z))=(1-avg p F)*(1-avg p G) := by
  have he (z : Roll) : (1-F z)*(1-G z)=1-F z-G z+pair F G z := by unfold pair;ring
  simp only [he,avg_add,avg_sub,avg_one,hi]
  ring

lemma mixture (p : Bias) (hi : avg p (pair F G)=avg p F*avg p G) (a b : ℝ) :
    avg p (mix a b F G)=budget a b (1-avg p F) (1-avg p G) := by
  have he (z : Roll) : mix a b F G z=1+a*(1-F z)+b*(1-G z)+a*b*((1-F z)*(1-G z)) := by
    unfold mix budget;ring
  rw [funext he,avg_add,avg_add,avg_add,avg_one,avg_left,avg_left,avg_left,
    complement p hi,avg_compl,avg_compl]
  unfold budget;ring

def Envelope (p : Bias) (F : Kernel) (K : ℝ) :=
  ∀ D : Kernel, (∀ z, D z ∈ Set.Icc (0:ℝ) 1) →
    avg p (pair F D)^2 ≤ avg p D * K

lemma simple_envelope (p : Bias) (hF : ∀ z, F z ∈ Set.Icc (0:ℝ) 1) :
    Envelope p F (avg p F) := by
  intro D hD
  have hv (z : Roll) : 0 ≤ pair F D z := mul_nonneg (hF z).1 (hD z).1
  have h1 : avg p (pair F D) ≤ avg p D :=
    avg_mono p (fun z => mul_le_of_le_one_left (hD z).1 (hF z).2)
  have h2 : avg p (pair F D) ≤ avg p F :=
    avg_mono p (fun z => mul_le_of_le_one_right (hF z).1 (hD z).2)
  rw [sq]
  exact mul_le_mul h1 h2 (avg_nonneg hv _) (Soft.avg_unit _ hD).1

lemma mixed_envelope (p : Bias) (hF : ∀ z, F z=0 ∨ F z=1)
    (hG : ∀ z, G z=0 ∨ G z=1) (hi : avg p (pair F G)=avg p F*avg p G)
    (h : Legal a b (1-avg p F) (1-avg p G)) :
    Envelope p (mix a b F G) ((budget a b (1-avg p F) (1-avg p G))^2) := by
  intro D hD
  have hl (z : Roll) := mix_point h.apos h.bpos h.order (hF z) (hG z) (hD z)
  have hu (X : Kernel) (hX : ∀ z, X z=0 ∨ X z=1) : 1-avg p X ∈ Set.Icc (0:ℝ) 1 := by
    rw [←avg_compl]
    exact Soft.avg_unit _ (fun z => by rcases hX z with hz|hz <;> rw [hz] <;> norm_num)
  apply weighted_event (hu F hF) (hu G hG) (Soft.avg_unit _ hD) h
    (avg_nonneg (fun z => (hl z).1) p)
  · rw [←avg_left]
    exact avg_mono p (fun z => (hl z).2.1)
  · rw [←complement p hi,←avg_left,←avg_left,←avg_add]
    exact avg_mono p (fun z => (hl z).2.2.1)
  · rw [←complement p hi,←avg_compl p F,←avg_left,←avg_left,←avg_left,←avg_add,←avg_add]
    exact avg_mono p (fun z => (hl z).2.2.2.1)
  · rw [←mixture p hi,←avg_one p,←avg_sub,←avg_add]
    apply avg_mono
    intro z
    simp only [avg_one]
    exact (hl z).2.2.2.2

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
