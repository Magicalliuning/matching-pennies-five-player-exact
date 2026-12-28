import SoftLaw
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Soft
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section
variable {p : Bias} {t : Tab} {S T : Team} {i : Player} {g : Kernel} {a b m L R : ℝ}

def premium (m : ℝ) := Real.sqrt (9*m/(10-m))
def rebate (L R : ℝ) (g : Kernel) : Kernel := fun z => L-R*g z

lemma avg_unit (p : Bias) (hg : ∀ z, g z ∈ Set.Icc (0:ℝ) 1) :
    avg p g ∈ Set.Icc (0:ℝ) 1 :=
  ⟨avg_nonneg (fun z => (hg z).1) p, (avg_mono p (fun z => (hg z).2)).trans_eq (avg_one p)⟩

lemma premium_sq (hm : m ∈ Set.Icc (0:ℝ) 1) : premium m ^ 2 = 9*m/(10-m) :=
  Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hm.1) (by linarith [hm.2]))

lemma premium_nn (m : ℝ) : 0 ≤ premium m := Real.sqrt_nonneg _

lemma premium_cost (hm : m ∈ Set.Icc (0:ℝ) 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) m) (h : b ≤ a) :
    b^2 ≤ boost a * premium m^2 := by
  have hx : 0 < 10-m := by linarith [hm.2]
  have hu : 0 ≤ a*(10-a)-b*(10-b) := by
    linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 10-a-b by linarith [ha.2,hb.2,hm.2])]
  rw [premium_sq hm,←mul_div_assoc,le_div_iff₀ hx]
  unfold boost
  linarith only [mul_nonneg hm.1 hu,mul_nonneg hb.1 (sub_nonneg.mpr hb.2)]

lemma rebate_cost {c d : ℝ} (hm : m ∈ Set.Icc (0:ℝ) 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hr : 0 ≤ R) (hl : R ≤ 4/9*L) (h1 : c ≤ L*a) (h2 : c ≤ L*a-R*(m+a-1))
    (hc : 0 ≤ c) (hd : a^2 ≤ fee a ^ 2 *d) : c^2 ≤ d*(L-R*m)^2 := by
  have he : 0 ≤ L-R*m := by linarith only [hr,hl,mul_le_of_le_one_right hr hm.2]
  have hu : fee a*c ≤ a*(L-R*m) := by
    unfold fee
    linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ha.2),
      mul_le_mul_of_nonneg_left h2 ha.1,
      mul_nonneg (sub_nonneg.mpr hl) (mul_nonneg ha.1 (sub_nonneg.mpr ha.2))]
  have hq : 0 < fee a := by unfold fee;linarith only [ha.1]
  apply le_of_mul_le_mul_left _ (pow_pos hq 2)
  rw [←mul_pow,←mul_assoc]
  exact (pow_le_pow_left₀ (mul_nonneg hq.le hc) hu 2).trans
    (by rw [mul_pow];exact mul_le_mul_of_nonneg_right hd (sq_nonneg _))

lemma rise (hg : ∀ z, g z ∈ Set.Icc (0:ℝ) 1) (p : Bias) (b : Bool) (hi : T ⊆ nbrs i) :
    (avg p (fun z => g z*beam i b T z))^2 ≤
      comparison (tilt p b) i b T * premium (avg p g)^2 := by
  have he : avg p (fun z => g z*beam i b T z) ≤ comparison p i b T := by
    rw [←beam_mass p b hi]
    exact avg_mono p (fun z => mul_le_of_le_one_left (beam_range _ _ _ _).1 (hg z).2)
  exact (premium_cost (avg_unit p hg) (cmp_in p b i T)
    ⟨avg_nonneg (fun z => mul_nonneg (hg z).1 (beam_range _ _ _ _).1) p,
      avg_mono p (fun z => mul_le_of_le_one_right (hg z).1 (beam_range _ _ _ _).2)⟩ he).trans
      (mul_le_mul_of_nonneg_right (lift_pos _ _ _ _) (sq_nonneg _))

lemma fall (hg : ∀ z, g z ∈ Set.Icc (0:ℝ) 1) (p : Bias) (b : Bool) (hi : T ⊆ nbrs i)
    (hr : 0 ≤ R) (hl : R ≤ 4/9*L) :
    (avg p (fun z => rebate L R g z*beam i (!b) T z))^2 ≤
      comparison (tilt p b) i (!b) T * (L-R*avg p g)^2 := by
  apply rebate_cost (avg_unit p hg) (cmp_in p (!b) i T) hr hl _ _ _ (lift_neg _ _ _ _)
  · rw [←beam_mass p _ hi,←avg_left]
    apply avg_mono
    intro z
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (mul_nonneg hr (hg z).1)) (beam_range _ _ _ _).1
  · rw [←beam_mass p _ hi,←avg_left,←avg_add,←avg_one p,←avg_sub,←avg_left,←avg_sub]
    apply avg_mono
    intro z
    unfold rebate
    linarith only [mul_nonneg hr (mul_nonneg (sub_nonneg.mpr (hg z).2)
      (sub_nonneg.mpr (beam_range i (!b) T z).2))]
  · exact avg_nonneg (fun z => mul_nonneg
      (show 0 ≤ L-R*g z by linarith only [mul_le_of_le_one_right hr (hg z).2,hr,hl])
      (beam_range i (!b) T z).1) _

theorem two_col (ht : Admissible t) (hi : i ∉ S) (hc : S.card=4)
    (huse : Uses (star i) g) (hg : ∀ z, g z ∈ Set.Icc (0:ℝ) 1)
    (hr : 0 ≤ R) (hl : R ≤ 4/9*L) (p : Bias) (b : Bool) :
    ∃ q ∈ Set.Icc (0:ℝ) 1, pay t p b S g ≤ premium (avg p g)*q^2 ∧
      pay t p (!b) S (rebate L R g) ≤ (L-R*avg p g)*(1-q)^2 := by
  have hs : S ⊆ nbrs i :=
    fun j hj => Finset.mem_erase.mpr ⟨fun he => hi (he ▸ hj),Finset.mem_univ _⟩
  have h0 : Uses (star i) (rebate L R g) := by
    intro z y he
    unfold rebate
    rw [huse _ _ he]
  have hn : 0 ≤ L-R*avg p g :=
    by linarith only [hr,hl,mul_le_of_le_one_right hr (avg_unit p hg).2]
  have h1 := bound ht hi hc huse (premium_nn (avg p g)) (b:=b) (q:=tilt p b)
    (fun _ h => rise hg p b (h.trans hs))
  have h2 := bound ht hi hc h0 hn (b:= !b) (q:=tilt p b) (p:=p)
    (fun _ h => fall hg p b (h.trans hs) hr hl)
  have h3 := level_both t p (tilt p b) b hi hc
  rw [h3] at h2
  exact ⟨_,⟨level_nn _ _ _ _ _ _,sub_nonneg.mp (h3 ▸ level_nn _ _ _ _ _ _)⟩,h1,h2⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Soft
