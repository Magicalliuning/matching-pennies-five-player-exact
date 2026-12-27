import Binary

namespace OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction
open MeasureTheory
variable {n : ℕ}

abbrev Outcome (n : ℕ) := Die n → Bool

noncomputable def bits (p : Die n → I) (u : Ω n) : Outcome n :=
  fun d => if u d ≤ p d then true else false

noncomputable def mass (p : Die n → I) (z : Outcome n) : ℝ :=
  ∏ d, if z d then (p d : ℝ) else 1 - (p d : ℝ)

private def cells (p : Die n → I) (z : Outcome n) (d : Die n) : Set I :=
  if z d then Set.Iic (p d) else Set.Ioi (p d)

private lemma atom_eq (p : Die n → I) (z : Outcome n) :
    {u | bits p u = z} = Set.univ.pi (cells p z) := by
  ext u
  simp only [Set.mem_ofPred_eq,funext_iff,Set.mem_pi,Set.mem_univ,true_implies]
  apply forall_congr'
  intro d
  cases he : z d <;> simp [bits,cells,he]

private lemma atom_meas (p : Die n → I) (z : Outcome n) :
    MeasurableSet {u | bits p u = z} := by
  rw [atom_eq]
  apply MeasurableSet.pi (Set.to_countable _)
  intro d _
  unfold cells
  split
  · exact measurableSet_Iic
  · exact measurableSet_Ioi

theorem atom_mass (p : Die n → I) (z : Outcome n) :
    (diceLaw n).real {u | bits p u = z} = mass p z := by
  rw [atom_eq,measureReal_def]
  unfold diceLaw mass
  rw [Measure.pi_pi,ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun d _ => ?_
  cases h : z d <;> simp [cells,h,unitInterval.volume_Iic,unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (p d).property.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (p d).property.2)]

lemma finite_integral (p : Die n → I) (F : Outcome n → ℝ) :
    (∫ u, F (bits p u) ∂diceLaw n) = ∑ z, mass p z * F z := by
  classical
  have : IsProbabilityMeasure (diceLaw n) := by unfold diceLaw; infer_instance
  have eq : (fun u => F (bits p u)) = fun u =>
      ∑ z : Outcome n, {x | bits p x = z}.indicator (fun _ => F z) u := by
    funext u
    simp [Set.indicator]
  rw [eq,integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro z _
    rw [integral_indicator (atom_meas p z),setIntegral_const,smul_eq_mul,atom_mass]
  · intro z _
    exact (integrable_const _).indicator (atom_meas p z)

noncomputable def headPoly (p : Die n → I) (t : Table n) : ℝ :=
  ∑ z : Outcome n, mass p z * ∏ i, (t i (fun d => z d.1) : ℝ)

noncomputable def tailPoly (p : Die n → I) (t : Table n) : ℝ :=
  ∑ z : Outcome n, mass p z * ∏ i, (1 - (t i (fun d => z d.1) : ℝ))

lemma head_eq (p : Die n → I) (t : Table n) :
    probAllHeads (bprofile p t) = headPoly p t :=
  finite_integral p (fun z => ∏ i, (t i (fun d => z d.1) : ℝ))

lemma tail_eq (p : Die n → I) (t : Table n) :
    probAllTails (bprofile p t) = tailPoly p t :=
  finite_integral p (fun z => ∏ i, (1 - (t i (fun d => z d.1) : ℝ)))

theorem polynomial_iff {r : ℝ} (hn : Odd n) (h5 : 5 ≤ n)
    (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hb : headScore ((n-3)/2) r (pairBias r) = tailScore ((n-3)/2) r (pairBias r)) :
    IsGreatest (groupPairsValues ((n-3)/2)) (value n) ↔
      ∀ (p : Die n → I) (t : Table n), min (headPoly p t) (tailPoly p t) ≤
        headScore ((n-3)/2) r (pairBias r) := by
  simpa only [head_eq,tail_eq] using binary_iff hn h5 hr hb

abbrev Param (n : ℕ) := (Die n → I) × Table n
noncomputable def score (z : Param n) : ℝ := min (headPoly z.1 z.2) (tailPoly z.1 z.2)

lemma mass_cont (z : Outcome n) :
    Continuous (fun x : Param n => mass x.1 z) := by
  unfold mass
  refine continuous_finsetProd _ fun d _ => ?_
  have hc : Continuous (fun x : Param n => (x.1 d : ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply d).comp continuous_fst)
  by_cases hz : z d = true
  · simp only [if_pos hz]
    exact hc
  · simp only [if_neg hz]
    exact continuous_const.sub hc

lemma response_cont (i : Fin n) (z : Outcome n) :
    Continuous (fun x : Param n => (x.2 i (fun d => z d.1) : ℝ)) :=
  continuous_subtype_val.comp ((continuous_apply _).comp
    ((continuous_apply i).comp continuous_snd))

lemma score_cont : Continuous (score (n:=n)) := by
  unfold score headPoly tailPoly
  apply Continuous.min
  · refine continuous_finsetSum _ fun z _ => (mass_cont z).mul ?_
    exact continuous_finsetProd _ fun i _ => response_cont i z
  · refine continuous_finsetSum _ fun z _ => (mass_cont z).mul ?_
    exact continuous_finsetProd _ fun i _ => continuous_const.sub (response_cont i z)

theorem value_attained (n : ℕ) :
    IsGreatest (Set.range (score (n:=n))) (value n) := by
  have hn : (Set.univ : Set (Param n)).Nonempty :=
    ⟨(fun _ => 0,fun _ _ => 0),Set.mem_univ _⟩
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn hn score_cont.continuousOn
  have top (y : Param n) : score y ≤ score x := hx (Set.mem_univ y)
  have hu : value n ≤ score x := by
    apply csSup_le
    · exact ⟨_,fun _ _ => (0 : I),fun _ => measurable_const,rfl⟩
    · rintro _ ⟨f,hf,rfl⟩
      by_contra! h
      obtain ⟨p,t,hpt⟩ := binary_witness f hf h
      rw [head_eq,tail_eq] at hpt
      exact (not_lt.mpr (top (p,t))) hpt
  have hl : score x ≤ value n := by
    apply le_csSup (payoffs_bounded n)
    exact ⟨bprofile x.1 x.2, bprofile_meas _ _,by rw [head_eq,tail_eq]; exact rfl⟩
  rw [le_antisymm hu hl]
  refine ⟨⟨x,rfl⟩,?_⟩
  rintro _ ⟨y,rfl⟩
  exact top y

#print axioms polynomial_iff
#print axioms value_attained

end OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction



namespace OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction
open MeasureTheory
variable {n : ℕ}

abbrev Global (n : ℕ) := Fin n → Ω n → I
def Visible (q : Global n) : Prop :=
  ∀ i u v, (∀ d : Die n, i ∈ d.val → u d = v d) → q i u = q i v

def IncOn (S : Finset (Die n)) (q : Global n) : Prop :=
  ∀ i u v, u ≤ v → (∀ d ∉ S, u d = v d) → q i u ≤ q i v

def PureOn (S : Finset (Die n)) (q : Global n) : Prop :=
  ∀ d ∈ S, ∀ i ∈ d.val, ∀ u, q i u = 0 ∨ q i u = 1

noncomputable def ave (d : Die n) (q : Ω n → I) (u : Ω n) : ℝ :=
  ∫ t, (q (fresh d (u,t)) : ℝ)

noncomputable def sorted (d : Die n) (q : Global n) : Global n :=
  fun i u => if i ∈ d.val then
    if 1 - ave d (q i) u < (u d : ℝ) then 1 else 0
  else q i u

lemma ave_meas (d : Die n) {q : Ω n → I} (h : Measurable q) :
    Measurable (ave d q) :=
  (measurable_subtype_coe.comp (h.comp (fresh_meas d))).stronglyMeasurable.integral_prod_right'.measurable

lemma ave_bounds (d : Die n) (q : Ω n → I) (u : Ω n) :
    ave d q u ∈ Set.Icc (0:ℝ) 1 :=
  unit_integral fun _ => (q _).property

lemma sorted_meas (d : Die n) {q : Global n} (h : ∀ i, Measurable (q i)) :
    ∀ i, Measurable (sorted d q i) := by
  intro i
  change Measurable (fun u : Ω n => if i ∈ d.val then
    if 1 - ave d (q i) u < (u d : ℝ) then (1 : I) else 0 else q i u)
  by_cases hi : i ∈ d.val
  · simp only [if_pos hi]
    apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_lt (measurable_const.sub (ave_meas d (h i)))
      (measurable_subtype_coe.comp (measurable_pi_apply d))
  · simpa only [if_neg hi] using h i

lemma sorted_visible (d : Die n) {q : Global n} (h : Visible q) :
    Visible (sorted d q) := by
  intro i u v huv
  by_cases hi : i ∈ d.val
  · have he : ave d (q i) u = ave d (q i) v := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun t => ?_
      refine congrArg Subtype.val (h i _ _ ?_)
      intro e he
      by_cases hh : e = d
      · subst e
        simp [fresh]
      · simp [fresh,Function.update_of_ne hh,huv e he]
    simp only [sorted,if_pos hi,he,huv d hi]
  · simpa only [sorted,if_neg hi] using h i u v huv

lemma sorted_pure {S : Finset (Die n)} (d : Die n) {q : Global n} (h : PureOn S q) :
    PureOn (insert d S) (sorted d q) := by
  intro e he i hi u
  by_cases h' : i ∈ d.val
  · simp only [sorted,if_pos h']
    split <;> simp
  · have he' : e ∈ S := (Finset.mem_insert.mp he).resolve_left (by rintro rfl; exact h' hi)
    simpa only [sorted,if_neg h'] using h e he' i hi u


lemma sorted_inc {S : Finset (Die n)} (d : Die n) {q : Global n}
    (hv : Visible q) (h : IncOn S q) (hm : ∀ i, Measurable (q i)) :
    IncOn (insert d S) (sorted d q) := by
  intro i u v huv hfix
  have hupdate (t : I) : q i (fresh d (u,t)) ≤ q i (fresh d (v,t)) := by
    apply h
    · intro e
      by_cases he : e = d
      · subst e; simp [fresh]
      · simpa only [fresh,Function.update_of_ne he] using huv e
    · intro e he
      by_cases hne : e = d
      · subst e; simp [fresh]
      · simpa only [fresh,Function.update_of_ne hne] using hfix e (by simp [hne,he])
  by_cases hi : i ∈ d.val
  · have hav : ave d (q i) u ≤ ave d (q i) v := by
      have hint (w : Ω n) :
          Integrable (fun t => (q i (fresh d (w,t)) : ℝ)) volume :=
        unit_integrable (measurable_subtype_coe.comp ((hm i).comp (measurable_update w)))
          (fun _ => (q i _).property)
      exact integral_mono (hint u) (hint v) (fun t => hupdate t)
    have hdu : (u d : ℝ) ≤ (v d : ℝ) := huv d
    simp only [sorted,if_pos hi]
    by_cases hh : 1 - ave d (q i) u < (u d : ℝ)
    · rw [if_pos hh,if_pos (show 1 - ave d (q i) v < (v d : ℝ) by linarith)]
    · rw [if_neg hh]
      split <;> simp
  · simp only [sorted,if_neg hi]
    have same (w : Ω n) : q i (fresh d (w,0)) = q i w := by
      apply hv
      intro e he
      have hne : e ≠ d := by rintro rfl; exact hi he
      simp [fresh,hne]
    simpa only [same] using hupdate 0


noncomputable def face (s : Bool) (a : I) : ℝ := if s then (a:ℝ) else 1-(a:ℝ)

lemma face_range (s : Bool) (a : I) : face s a ∈ Set.Icc (0:ℝ) 1 := by
  cases s
  · exact ⟨sub_nonneg.mpr a.property.2,sub_le_self _ a.property.1⟩
  · exact a.property

lemma face_meas (s : Bool) : Measurable (face s) := by
  cases s
  · exact measurable_const.sub measurable_subtype_coe
  · exact measurable_subtype_coe

noncomputable def stepAt (r t : I) : I := if r < t then 1 else 0

lemma step_mean (r : I) : (∫ t, (stepAt r t : ℝ)) = 1-(r:ℝ) := by
  have he : (fun t => (stepAt r t : ℝ)) = (Set.Ioi r).indicator (fun _ => (1:ℝ)) := by
    funext t
    by_cases h : r < t <;> simp [stepAt,Set.indicator,h]
  rw [he, integral_indicator measurableSet_Ioi,setIntegral_const,smul_eq_mul,mul_one]
  simp only [measureReal_def,unitInterval.volume_Ioi,ENNReal.toReal_ofReal (sub_nonneg.mpr r.property.2)]

lemma step_meas (r : I) : Measurable (stepAt r) :=
  Measurable.ite (measurableSet_Ioi (a:=r)) measurable_const measurable_const

lemma faces_step (s : Bool) (r : I) (f : I → I) (hf : Measurable f)
    (he : (∫ t, (f t : ℝ)) = 1-(r:ℝ)) :
    (∫ t, face s (f t)) = ∫ t, face s (stepAt r t) := by
  cases s
  · change (∫ t, 1-(f t : ℝ)) = ∫ t, 1-(stepAt r t : ℝ)
    have i₁ : Integrable (fun t => (f t : ℝ)) volume :=
      unit_integrable (measurable_subtype_coe.comp hf) (fun t => (f t).property)
    have i₂ : Integrable (fun t => (stepAt r t : ℝ)) volume :=
      unit_integrable (measurable_subtype_coe.comp (step_meas r)) (fun t => (stepAt r t).property)
    rw [integral_sub (integrable_const 1) i₁,integral_sub (integrable_const 1) i₂,step_mean,he]
  · exact he.trans (step_mean r).symm


lemma step_pair (s : Bool) (r q : I) (f g : I → I) (hf : Measurable f) (hg : Measurable g)
    (he : (∫ t, (f t : ℝ)) = 1-(r:ℝ)) (hk : (∫ t, (g t : ℝ)) = 1-(q:ℝ)) :
    (∫ t, face s (f t) * face s (g t)) ≤
      ∫ t, face s (stepAt r t) * face s (stepAt q t) := by
  have hi : Integrable (fun t => face s (f t) * face s (g t)) volume :=
    unit_integrable (((face_meas s).comp hf).mul ((face_meas s).comp hg)) (fun t =>
      ⟨mul_nonneg (face_range _ _).1 (face_range _ _).1,
       mul_le_one₀ (face_range _ _).2 (face_range _ _).1 (face_range _ _).2⟩)
  have h1 : (∫ t, face s (f t) * face s (g t)) ≤ ∫ t, face s (stepAt r t) := by
    rw [← faces_step s r f hf he]
    exact integral_mono hi (unit_integrable ((face_meas s).comp hf) (fun _ => face_range _ _))
      fun t => mul_le_of_le_one_right (face_range s (f t)).1 (face_range s (g t)).2
  have h2 : (∫ t, face s (f t) * face s (g t)) ≤ ∫ t, face s (stepAt q t) := by
    rw [← faces_step s q g hg hk]
    exact integral_mono hi (unit_integrable ((face_meas s).comp hg) (fun _ => face_range _ _))
      fun t => mul_le_of_le_one_left (face_range s (g t)).1 (face_range s (f t)).2
  rcases le_total r q with hrq|hqr
  · have hh (t : I) : face s (stepAt r t) * face s (stepAt q t) =
        face s (stepAt (if s then q else r) t) := by
      by_cases h : q < t
      · cases s <;> simp [face,stepAt,h,hrq.trans_lt h]
      · cases s <;> by_cases u : r < t <;> simp [face,stepAt,h,u]
    simp_rw [hh]
    cases s
    · exact h1
    · exact h2
  · have hh (t : I) : face s (stepAt r t) * face s (stepAt q t) =
        face s (stepAt (if s then r else q) t) := by
      by_cases h : r < t
      · cases s <;> simp [face,stepAt,h,hqr.trans_lt h]
      · cases s <;> by_cases u : q < t <;> simp [face,stepAt,h,u]
    simp_rw [hh]
    cases s
    · exact h2
    · exact h1

private lemma resample (d : Die n) {f : Ω n → ℝ} (h : Measurable f)
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, f x ∂diceLaw n) = ∫ x, (∫ y, f (fresh d (x,y))) ∂diceLaw n := by
  have : IsProbabilityMeasure (diceLaw n) := prob_law n
  have hi : Integrable (fun z => f (fresh d z)) ((diceLaw n).prod volume) :=
    unit_integrable (h.comp (fresh_meas d)) fun z => hf _
  have he := integral_map (μ := (diceLaw n).prod volume)
    (fresh_meas d).aemeasurable h.aestronglyMeasurable
  rw [fresh_law] at he
  exact he.trans (integral_prod _ hi)

private lemma split_two {i j : Fin n} (hne : i ≠ j) (v : Fin n → ℝ) :
    (∏ a, v a) = (v i * v j) * ∏ a ∈ (Finset.univ.erase i).erase j, v a := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩
  rw [mul_assoc,Finset.mul_prod_erase _ _ hj,Finset.mul_prod_erase _ _ (Finset.mem_univ _)]



noncomputable def cutoff (d : Die n) (q : Ω n → I) (u : Ω n) : I :=
  ⟨1 - ave d q u,sub_nonneg.mpr (ave_bounds d q u).2,sub_le_self _ (ave_bounds d q u).1⟩

lemma sorted_formula (d : Die n) (q : Global n) (u : Ω n) (a : Fin n)
    (ha : a ∈ d.val) (t : I) :
    sorted d q a (fresh d (u,t)) = stepAt (cutoff d (q a) u) t := by
  have he : ave d (q a) (fresh d (u,t)) = ave d (q a) u := by
    simp only [ave,fresh,Function.update_idem]
  simp only [sorted,if_pos ha,he,stepAt]
  simp only [fresh,Function.update_self]
  rfl

lemma sorted_comparison (d : Die n) {q : Global n}
    (hm : ∀ i, Measurable (q i)) (hv : Visible q) (s : Bool) (u : Ω n) :
    (∫ t, ∏ i, face s (q i (fresh d (u,t)))) ≤
      ∫ t, ∏ i, face s (sorted d q i (fresh d (u,t))) := by
  obtain ⟨i,j,hne,hd⟩ := Finset.card_eq_two.mp d.property
  have ide : i ∈ d.val := by simp [hd]
  have jde : j ∈ d.val := by simp [hd]
  let rest := (Finset.univ.erase i).erase j
  have hout (a : Fin n) (ha : a ∈ rest) : a ∉ d.val := by
    rw [hd]
    simp only [rest,Finset.mem_erase,Finset.mem_univ,and_true] at ha
    simp [ha.1,ha.2]
  have hfix (a : Fin n) (ha : a ∈ rest) (t : I) :
      q a (fresh d (u,t)) = q a u := by
    apply hv
    intro e he
    have hh : e ≠ d := by rintro rfl; exact hout a ha he
    simp [fresh,hh]
  have hprod (t : I) : (∏ a, face s (q a (fresh d (u,t)))) =
      (face s (q i (fresh d (u,t))) * face s (q j (fresh d (u,t)))) *
        ∏ a ∈ rest, face s (q a u) := by
    rw [split_two hne]
    congr 1
    exact Finset.prod_congr rfl fun a ha => congrArg (face s) (hfix a ha t)
  have hnew (t : I) : (∏ a, face s (sorted d q a (fresh d (u,t)))) =
      (face s (stepAt (cutoff d (q i) u) t) * face s (stepAt (cutoff d (q j) u) t)) *
        ∏ a ∈ rest, face s (q a u) := by
    rw [split_two hne,sorted_formula d q u i ide,sorted_formula d q u j jde]
    congr 1
    refine Finset.prod_congr rfl fun a ha => ?_
    simp only [sorted,if_neg (hout a ha),hfix a ha t]
  simp_rw [hprod,hnew]
  rw [integral_mul_const,integral_mul_const]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun a _ => (face_range s (q a u)).1)
  exact step_pair s _ _ (fun t => q i (fresh d (u,t))) (fun t => q j (fresh d (u,t)))
    ((hm i).comp (measurable_update u)) ((hm j).comp (measurable_update u))
    (by simp only [cutoff,sub_sub_cancel]; rfl) (by simp only [cutoff,sub_sub_cancel]; rfl)


noncomputable def eventValue (s : Bool) (q : Global n) : ℝ :=
  ∫ u, ∏ i, face s (q i u) ∂diceLaw n

lemma sorted_gain (d : Die n) {q : Global n}
    (hm : ∀ i, Measurable (q i)) (hv : Visible q) (s : Bool) :
    eventValue s q ≤ eventValue s (sorted d q) := by
  have : IsProbabilityMeasure (diceLaw n) := prob_law n
  have aux (r : Global n) (h : ∀ i, Measurable (r i)) :
      eventValue s r = ∫ u, (∫ t, ∏ i, face s (r i (fresh d (u,t)))) ∂diceLaw n ∧
      Integrable (fun u => ∫ t, ∏ i, face s (r i (fresh d (u,t)))) (diceLaw n) := by
    have hfm : Measurable (fun u => ∏ i, face s (r i u)) :=
      Finset.measurable_prod _ fun i _ => (face_meas s).comp (h i)
    have hfb (u) : (∏ i, face s (r i u)) ∈ Set.Icc (0:ℝ) 1 :=
      unit_prod (fun i => face_range _ _)
    refine ⟨resample d hfm hfb,?_⟩
    exact unit_integrable
      ((hfm.comp (fresh_meas d)).stronglyMeasurable.integral_prod_right'.measurable)
      (fun u => unit_integral fun _ => hfb _)
  obtain ⟨e₁,i₁⟩ := aux q hm
  obtain ⟨e₂,i₂⟩ := aux _ (sorted_meas d hm)
  rw [e₁,e₂]
  exact integral_mono i₁ i₂ (sorted_comparison d hm hv s)

theorem sort_all (S : Finset (Die n)) (q : Global n)
    (hm : ∀ i, Measurable (q i)) (hv : Visible q) :
    ∃ r : Global n, (∀ i, Measurable (r i)) ∧ Visible r ∧ IncOn S r ∧
      PureOn S r ∧ (∀ s, eventValue s q ≤ eventValue s r) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨q,hm,hv,?_,by simp [PureOn],fun _ => le_rfl⟩
    intro i u v _ h
    have he : u = v := funext fun d => h d (Finset.notMem_empty _)
    rw [he]
  | @insert d S _ ih =>
    obtain ⟨r,hr,hv',hs,hp,hg⟩ := ih
    exact ⟨sorted d r,sorted_meas d hr,sorted_visible d hv',sorted_inc d hv' hs hr,
      sorted_pure d hp,fun s => (hg s).trans (sorted_gain d hr hv' s)⟩

#print axioms sort_all

end OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction



namespace OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction
open MeasureTheory
variable {n : ℕ}

def Admissible (t : Table n) : Prop :=
  (∀ i, Monotone (t i)) ∧ (∀ i w, t i w = 0 ∨ t i w = 1)

noncomputable def fill (i : Fin n) (x y : Ω n) (z : SeenDie n i → Bool) : Ω n :=
  fun d => if h : i ∈ d.val then if z ⟨d,h⟩ then x d else y d else 0

lemma fill_mono (i : Fin n) {x y : Ω n} (h : y ≤ x) :
    Monotone (fill i x y) := by
  intro z w hzw d
  by_cases h' : i ∈ d.val
  · simp only [fill,dif_pos h']
    have hu := hzw ⟨d,h'⟩
    cases hz : z ⟨d,h'⟩ <;> cases hw : w ⟨d,h'⟩ <;>
      simp [hz,hw,h d] at hu ⊢
    exact False.elim ((by decide : ¬ (true ≤ false)) hu)
  · simp [fill,h']

lemma pure_all (hn : 2 ≤ n) {q : Global n} (hp : PureOn Finset.univ q)
    (i : Fin n) (u : Ω n) : q i u = 0 ∨ q i u = 1 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j,hj⟩ := exists_ne i
  let d : Die n := ⟨{i,j},by simp [hj.symm]⟩
  exact hp d (Finset.mem_univ d) i (by simp [d]) u

theorem pure_witness {b : ℝ} (hn : 2 ≤ n) (f : Profile n)
    (hf : ∀ i, Measurable (f i)) (h : b < min (probAllHeads f) (probAllTails f)) :
    ∃ (p : Die n → I) (t : Table n), Admissible t ∧ b < min (headPoly p t) (tailPoly p t) := by
  let q : Global n := fun i u => f i (fun d => u d.1)
  have hq (i) : Measurable (q i) :=
    (hf i).comp (measurable_pi_lambda _ fun d => measurable_pi_apply d.val)
  have hv : Visible q := by
    intro i u v huv
    have e : (fun d : SeenDie n i => u d.val) = (fun d => v d.val) :=
      funext fun d => huv d.val d.property
    exact congrArg (f i) e
  obtain ⟨r,hr,vr,ir,pr,gain⟩ := sort_all Finset.univ q hq hv
  have hH : b < eventValue true r := (lt_min_iff.mp h).1.trans_le (gain true)
  have hT : b < eventValue false r := (lt_min_iff.mp h).2.trans_le (gain false)
  obtain ⟨a,_,hs,_,hH',hT'⟩ := compress Finset.univ
    (f := fun u => ∏ i, face true (r i u)) (g := fun u => ∏ i, face false (r i u))
    (Finset.measurable_prod _ fun i _ => (face_meas true).comp (hr i))
    (Finset.measurable_prod _ fun i _ => (face_meas false).comp (hr i))
    (fun u => unit_prod fun i => face_range true (r i u))
    (fun u => unit_prod fun i => face_range false (r i u)) hH hT
  choose p x y hxy hh using fun d => hs d (Finset.mem_univ d)
  let t : Table n := fun i z => r i (fill i x y z)
  have had : Admissible t :=
    ⟨fun i _ _ hz => ir i _ _ (fill_mono i hxy hz) (by simp),
      fun i _ => pure_all hn pr i _⟩
  have eq (i) (u : Ω n) :
      bprofile p t i (fun d => u d.1) = r i (reindex a u) := by
    apply vr
    intro d hd
    by_cases he : u d ≤ p d <;> simp [fill,hd,reindex,hh,choose,he]
  refine ⟨p,t,had,?_⟩
  rw [← head_eq,← tail_eq]
  unfold probAllHeads probAllTails
  simp only [eq]
  exact lt_min_iff.mpr ⟨hH',hT'⟩

theorem monotone_iff {r : ℝ} (hn : Odd n) (h5 : 5 ≤ n)
    (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hb : headScore ((n-3)/2) r (pairBias r) = tailScore ((n-3)/2) r (pairBias r)) :
    IsGreatest (groupPairsValues ((n-3)/2)) (value n) ↔
      ∀ (p : Die n → I) (t : Table n), Admissible t → min (headPoly p t) (tailPoly p t) ≤
        headScore ((n-3)/2) r (pairBias r) := by
  constructor
  · intro h p t _
    exact (polynomial_iff hn h5 hr hb).mp h p t
  · intro h
    rw [remaining_iff hn h5 hr hb]
    intro f hf
    by_contra! hh
    obtain ⟨p,t,had,hpt⟩ := pure_witness (by omega) f hf hh
    exact (not_lt.mpr (h p t had)) hpt


lemma admissible_closed (n : ℕ) :
    IsClosed {z : Param n | Admissible z.2} := by
  have e : {z : Param n | Admissible z.2} =
      (⋂ i : Fin n, ⋂ u : SeenDie n i → Bool, ⋂ v : SeenDie n i → Bool, ⋂ (_ : u ≤ v), {z : Param n | z.2 i u ≤ z.2 i v}) ∩
      (⋂ i, ⋂ u, ({z : Param n | z.2 i u = 0} ∪ {z : Param n | z.2 i u = 1})) := by
    ext z
    simp only [Set.mem_ofPred_eq,Admissible,Monotone,Set.mem_inter_iff,Set.mem_iInter,
      Set.mem_union]
  rw [e]
  have hc (i : Fin n) (u : SeenDie n i → Bool) :
      Continuous (fun z : Param n => z.2 i u) :=
    (continuous_apply u).comp ((continuous_apply i).comp continuous_snd)
  apply IsClosed.inter
  · exact isClosed_iInter fun i => isClosed_iInter fun u => isClosed_iInter fun v =>
      isClosed_iInter fun _ => isClosed_le (hc i u) (hc i v)
  · exact isClosed_iInter fun i => isClosed_iInter fun u =>
      (isClosed_eq (hc i u) continuous_const).union (isClosed_eq (hc i u) continuous_const)

theorem monotone_max (hn : 2 ≤ n) :
    IsGreatest (score '' {z : Param n | Admissible z.2}) (value n) := by
  have hs : {z : Param n | Admissible z.2}.Nonempty := by
    refine ⟨(fun _ => 0,fun _ _ => 0),?_,?_⟩
    · exact fun _ _ _ _ => le_rfl
    · exact fun _ _ => Or.inl rfl
  obtain ⟨x,hx,ht⟩ := (admissible_closed n).isCompact.exists_isMaxOn hs score_cont.continuousOn
  have hv := value_attained n
  have hle : score x ≤ value n := hv.2 ⟨x,rfl⟩
  have hge : value n ≤ score x := by
    obtain ⟨⟨p,t⟩,e⟩ := hv.1
    by_contra! h
    rw [← e] at h
    change score x < min (headPoly p t) (tailPoly p t) at h
    rw [← head_eq,← tail_eq] at h
    obtain ⟨p',t',had,h'⟩ := pure_witness hn _ (bprofile_meas p t) h
    exact (not_lt.mpr (ht (show (p',t') ∈ {z : Param n | Admissible z.2} from had))) h'
  refine ⟨⟨x,hx,le_antisymm hle hge⟩,?_⟩
  rintro _ ⟨y,_,rfl⟩
  exact hv.2 ⟨y,rfl⟩

#print axioms monotone_max

#print axioms pure_witness
#print axioms monotone_iff

end OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction
