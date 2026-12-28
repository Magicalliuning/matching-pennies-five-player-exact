import TwoHighPrice
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TwoHigh
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {r : Triangle} {t : Tab} {b : Bool} {F G : Kernel}
  {s x y z m n u v' h k l D K M w : ℝ}

lemma saving_cap (hm : m∈Set.Icc (0:ℝ) 1) (hn : n∈Set.Icc (0:ℝ) 1)
    (hu : u∈Set.Icc (0:ℝ) 1) (he : u^2=m*n) (hD : 0≤D) (hk : k∈Set.Icc (0:ℝ) 1)
    (h1 : D≤3*k) (h2 : D≤2*k+(1-m)*(1-n)) (h3 : D≤k+(2-m-n)) :
    D^2 ≤ k*(9/scale u)^2 := by
  obtain ⟨h4,h5,h6⟩ := budget_three hm hn hu he
  rcases le_total k ((1-m)*(1-n)) with hh|hh
  · exact chord (r:=3) (s:=0) hk.1 hh (by simp) (by simpa using h4) hD (by simpa using h1)
  rcases le_total k (1-m*n) with hl|hl
  · apply chord (r:=2) (s:=(1-m)*(1-n)) hh hl _ _ hD h2
    · linarith only [h4]
    linarith only [h5]
  exact chord (r:=1) (s:=2-m-n) hl hk.2 (by linarith only [h5]) (by linarith only [h6])
    hD (by simpa only [one_mul] using h3)

def factor (p : Bias) (F G : Kernel) := scale (Real.sqrt (avg p F*avg p G))

lemma geom (hm : m∈Set.Icc (0:ℝ) 1) (hn : n∈Set.Icc (0:ℝ) 1) :
    Real.sqrt (m*n)∈Set.Icc (0:ℝ) 1 ∧ Real.sqrt (m*n)^2=m*n := by
  have hh := Real.sq_sqrt (mul_nonneg hm.1 hn.1)
  exact ⟨⟨Real.sqrt_nonneg _,le_of_sq_le_sq
    (by rw [one_pow,hh];exact mul_le_one₀ hm.2 hn.1 hn.2) zero_le_one⟩,hh⟩

def plusW (F G : Kernel) : Kernel := fun z => 3+5*pair F G z
def minusW (F G : Kernel) : Kernel := fun z => 3-F z-G z

lemma plusW_bound (p : Bias) (hf : ∀ z, F z=0 ∨ F z=1) (hg : ∀ z, G z=0 ∨ G z=1)
    (hi : avg p (pair F G)=avg p F*avg p G) :
    Envelope p (plusW F G) ((factor p F G)^2) := by
  intro D hD
  have hm := Soft.avg_unit p (binary_unit hf)
  have hn := Soft.avg_unit p (binary_unit hg)
  have hh (z : Roll) :
      0 ≤ pair (plusW F G) D z ∧ pair (plusW F G) D z ≤ 8*D z ∧
      pair (plusW F G) D z≤3*D z+5*pair F G z := by
    have ht := hD z
    unfold plusW pair
    rcases hf z with h|h <;> rcases hg z with e|e <;> simp only [h,e] <;>
      refine ⟨?_,?_,?_⟩ <;> linarith only [ht.1,ht.2]
  apply premium_cap hm hn (geom hm hn).1 (geom hm hn).2
    (avg_nonneg (fun z => (hh z).1) p) (Soft.avg_unit p hD)
  · rw [←avg_left]
    exact avg_mono p fun z => (hh z).2.1
  rw [mul_assoc 5,←hi,←avg_law]
  exact avg_mono p fun z => (hh z).2.2

lemma minusW_bound (p : Bias) (hf : ∀ z, F z=0 ∨ F z=1) (hg : ∀ z, G z=0 ∨ G z=1)
    (hi : avg p (pair F G)=avg p F*avg p G) :
    Envelope p (minusW F G) ((9/factor p F G)^2) := by
  intro D hD
  have hm := Soft.avg_unit p (binary_unit hf)
  have hn := Soft.avg_unit p (binary_unit hg)
  have hh (z : Roll) :
      0≤pair (minusW F G) D z ∧ pair (minusW F G) D z≤3*D z ∧
      pair (minusW F G) D z≤2*D z+(1-F z)*(1-G z) ∧
      pair (minusW F G) D z≤D z+(2-F z-G z) := by
    have ht := hD z
    unfold minusW pair
    rcases hf z with h|h <;> rcases hg z with e|e <;> simp only [h,e] <;>
      refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ht.1,ht.2]
  apply saving_cap hm hn (geom hm hn).1 (geom hm hn).2
    (avg_nonneg (fun z => (hh z).1) p) (Soft.avg_unit p hD)
  · rw [←avg_left]
    exact avg_mono p fun z => (hh z).2.1
  · rw [←complement p hi,←avg_left,←avg_add]
    exact avg_mono p fun z => (hh z).2.2.1
  rw [←avg_const p 2,←avg_sub,←avg_sub,←avg_add]
  exact avg_mono p fun z => (hh z).2.2.2

lemma push (hf : Envelope p F (K^2)) (hk : 0≤K) (h : Uses (internal r.teamᶜ)ᶜ F)
    (t : Tab) (b : Bool) :
    Soft.pay t p b r.teamᶜ F ≤ K*rest t p b r.team^2 := by
  apply le_of_sq_le_sq _ (mul_nonneg hk (sq_nonneg _))
  have hc : r.teamᶜ.card=4 := by rw [Finset.card_compl,r.team_card];rfl
  rw [mul_pow,mul_comm (K^2)]
  exact (hf.outer (sq_nonneg _) h t b).trans (mul_le_mul_of_nonneg_right
    (prod_four hc (fun _ => avg_nonneg (fun _ => (face_range _ _).1) _)) (sq_nonneg _))


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TwoHigh
