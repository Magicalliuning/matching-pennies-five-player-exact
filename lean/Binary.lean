import Construction

/-!
A strict two-payoff threshold can be preserved using two atoms per die.
The separation step below only uses integration and elementary real inequalities.
-/

namespace OMA.S_matching_pennies_pairwise_shared_dice
open MeasureTheory
namespace BinaryReduction

variable {n : ℕ}
abbrev I := unitInterval

lemma rect_mix {a b c d : ℝ} (h :
    max (-c) 0 * max (-b) 0 < max a 0 * max d 0) :
    ∃ p : I, 0 < (p : ℝ) * a + (1 - (p : ℝ)) * c ∧
             0 < (p : ℝ) * b + (1 - (p : ℝ)) * d := by
  have hp := lt_of_le_of_lt
    (mul_nonneg (le_max_right (-c) (0:ℝ)) (le_max_right (-b) (0:ℝ))) h
  have ha : 0 < a := by
    by_contra! hn
    rw [max_eq_right hn, zero_mul] at hp
    exact lt_irrefl _ hp
  have hd : 0 < d := by
    by_contra! hn
    rw [max_eq_right hn, mul_zero] at hp
    exact lt_irrefl _ hp
  rw [max_eq_left ha.le,max_eq_left hd.le] at h
  let u := max (-c) 0
  let v := max (-b) 0
  have hu : 0 ≤ u := le_max_right _ _
  have hv : 0 ≤ v := le_max_right _ _
  have hx : 0 < a + u := by linarith
  have hy : 0 < d + v := by linarith
  have hgap : u / (a+u) < d / (d+v) := by
    rw [div_lt_div_iff₀ hx hy]
    change u * v < a * d at h
    nlinarith
  obtain ⟨p,hpl,hpr⟩ := exists_between hgap
  have hp0 := lt_of_le_of_lt (div_nonneg hu hx.le) hpl
  have hp1 : p < 1 := lt_of_lt_of_le hpr (by rw [div_le_iff₀ hy]; linarith)
  rw [div_lt_iff₀ hx] at hpl
  rw [lt_div_iff₀ hy] at hpr
  refine ⟨⟨p,hp0.le,hp1.le⟩,?_,?_⟩
  · change 0 < p * a + (1-p) * c
    have hm := mul_le_mul_of_nonneg_left (show -c ≤ u from le_max_left _ _) (sub_nonneg.mpr hp1.le)
    nlinarith
  · change 0 < p * b + (1-p) * d
    have hm := mul_le_mul_of_nonneg_left (show -b ≤ v from le_max_left _ _) hp0.le
    nlinarith

lemma max_zero_int {f : I → ℝ} (hf : Integrable f volume) :
    Integrable (fun x => max (f x) 0) volume := by
  have hi := (hf.add hf.norm).const_mul (1/2 : ℝ)
  refine hi.congr (Filter.Eventually.of_forall fun x => ?_)
  change (1/2:ℝ) * (f x + ‖f x‖) = max (f x) 0
  rw [Real.norm_eq_abs]
  rcases le_total 0 (f x) with a|a
  · rw [abs_of_nonneg a,max_eq_left a]; ring
  · rw [abs_of_nonpos a,max_eq_right a]; ring

lemma pos_integrals {f : I → ℝ} (hf : Integrable f volume)
    (h : 0 < ∫ x, f x) :
    (∫ x, max (-f x) 0) < ∫ x, max (f x) 0 := by
  have hdiff : (fun x => max (f x) 0 - max (-f x) 0) = f := by
    funext x
    rcases le_total 0 (f x) with l|l
    · rw [max_eq_left l,max_eq_right (neg_nonpos.mpr l),sub_zero]
    · rw [max_eq_right l,max_eq_left (neg_nonneg.mpr l),zero_sub,neg_neg]
  apply sub_pos.mp
  have hn : Integrable (fun x => max (-f x) 0) volume := max_zero_int hf.neg
  rw [← integral_sub (max_zero_int hf) hn]
  rwa [hdiff]

theorem two_atoms {f g : I → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    {b : ℝ} (h₁ : b < ∫ x, f x) (h₂ : b < ∫ x, g x) :
    ∃ x y p : I, b < (p : ℝ) * f x + (1-(p : ℝ)) * f y ∧
                 b < (p : ℝ) * g x + (1-(p : ℝ)) * g y := by
  let F := fun x => f x - b
  let G := fun x => g x - b
  have hF : Integrable F volume := hf.sub (integrable_const b)
  have hG : Integrable G volume := hg.sub (integrable_const b)
  have pF := pos_integrals hF (by
    unfold F
    rw [integral_sub hf (integrable_const b),integral_const,probReal_univ,one_smul]
    exact sub_pos.mpr h₁)
  have pG := pos_integrals hG (by
    unfold G
    rw [integral_sub hg (integrable_const b),integral_const,probReal_univ,one_smul]
    exact sub_pos.mpr h₂)
  have negF : 0 ≤ ∫ x, max (-F x) 0 := integral_nonneg fun _ => le_max_right _ _
  have negG : 0 ≤ ∫ x, max (-G x) 0 := integral_nonneg fun _ => le_max_right _ _
  have hex : ∃ x y, max (-F y) 0 * max (-G x) 0 < max (F x) 0 * max (G y) 0 := by
    by_contra! hn
    have bound (x : I) :
        max (F x) 0 * (∫ y, max (G y) 0) ≤ (∫ y, max (-F y) 0) * max (-G x) 0 := by
      rw [← integral_const_mul,← integral_mul_const]
      exact integral_mono ((max_zero_int hG).const_mul _)
        ((max_zero_int hF.neg).mul_const _) (hn x)
    have opp : (∫ x, max (F x) 0) * (∫ x, max (G x) 0) ≤
        (∫ x, max (-F x) 0) * (∫ x, max (-G x) 0) := by
      rw [← integral_mul_const,← integral_const_mul]
      exact integral_mono ((max_zero_int hF).mul_const _)
        ((max_zero_int hG.neg).const_mul _) bound
    exact (not_lt.mpr opp) ((mul_le_mul_of_nonneg_right pF.le negG).trans_lt
      (mul_lt_mul_of_pos_left pG (negF.trans_lt pF)))
  obtain ⟨x,y,hxy⟩ := hex
  obtain ⟨p,hpx,hpy⟩ := rect_mix hxy
  unfold F at hpx
  unfold G at hpy
  exact ⟨x,y,p,by linarith,by linarith⟩


lemma ordered_atoms {f g : I → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    {b : ℝ} (h₁ : b < ∫ x, f x) (h₂ : b < ∫ x, g x) :
    ∃ x y p : I, y ≤ x ∧ b < (p : ℝ) * f x + (1-(p : ℝ)) * f y ∧
                 b < (p : ℝ) * g x + (1-(p : ℝ)) * g y := by
  obtain ⟨x,y,p,hx,hy⟩ := two_atoms hf hg h₁ h₂
  rcases le_total y x with h|h
  · exact ⟨x,y,p,h,hx,hy⟩
  · refine ⟨y,x,⟨1-(p:ℝ),sub_nonneg.mpr p.property.2,sub_le_self _ p.property.1⟩,h,?_,?_⟩
    · change b < (1-(p:ℝ)) * f y + (1-(1-(p:ℝ))) * f x
      linarith
    · change b < (1-(p:ℝ)) * g y + (1-(1-(p:ℝ))) * g x
      linarith

abbrev Ω (n : ℕ) := Die n → unitInterval

lemma prob_law (n : ℕ) : IsProbabilityMeasure (diceLaw n) := by
  unfold diceLaw
  infer_instance

lemma unit_integrable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (h : Measurable f) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Integrable f μ := by
  refine (integrable_const (1:ℝ)).mono' h.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (hf x).1]
  exact (hf x).2

lemma unit_integral {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, f x ∂μ) ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg fun x => (hf x).1, ?_⟩
  calc
    _ ≤ ∫ _x, (1:ℝ) ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => (hf x).1)
        (integrable_const _) (Filter.Eventually.of_forall fun x => (hf x).2)
    _ = 1 := by rw [integral_const,probReal_univ,one_smul]

lemma unit_sq {a : ℝ} (h : a ∈ Set.Icc (0:ℝ) 1) : a^2 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,pow_le_one₀ h.1 h.2⟩

lemma unit_prod {a : Fin n → ℝ} (h : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) :
    (∏ i, a i) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg fun i _ => (h i).1,
   Finset.prod_le_one (fun i _ => (h i).1) fun i _ => (h i).2⟩

def fresh (d : Die n) (z : Ω n × unitInterval) : Ω n :=
  Function.update z.1 d z.2

lemma fresh_meas (d : Die n) : Measurable (fresh d) := by
  refine measurable_pi_lambda _ fun e => ?_
  by_cases he : e = d
  · subst e
    simpa only [fresh, Function.update_self] using
      (measurable_snd : Measurable (Prod.snd : Ω n × unitInterval → unitInterval))
  · simp only [fresh, Function.update_of_ne he]
    exact (measurable_pi_apply _).comp measurable_fst

lemma fresh_law (d : Die n) :
    Measure.map (fresh d) ((diceLaw n).prod volume) = diceLaw n := by
  symm
  unfold diceLaw
  apply Measure.pi_eq
  intro s hs
  let a : Finset (Die n) := Finset.univ.erase d
  have he : fresh d ⁻¹' (Set.univ.pi s) = ((a : Set (Die n)).pi s) ×ˢ (s d) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_prod,Set.mem_pi,Set.mem_univ,true_implies,
      Finset.mem_coe,a,Finset.mem_erase,Finset.mem_univ,and_true]
    constructor
    · intro h
      exact ⟨fun e hd => by simpa only [fresh,Function.update_of_ne hd] using h e,
        by simpa only [fresh,Function.update_self] using h d⟩
    · rintro ⟨h,hd⟩ e
      by_cases h' : e = d
      · subst e
        simpa only [fresh,Function.update_self] using hd
      · simpa only [fresh,Function.update_of_ne h'] using h e h'
  rw [Measure.map_apply (fresh_meas d) (MeasurableSet.pi (Set.to_countable _) fun i _ => hs i),
    he, Measure.prod_prod, Measure.pi_pi_finset]
  exact Finset.prod_erase_mul _ _ (Finset.mem_univ d)



noncomputable def choose (p x y t : I) : I := if t ≤ p then x else y

lemma choose_meas (p x y : I) : Measurable (choose p x y) :=
  Measurable.ite (measurableSet_Iic (a := p)) measurable_const measurable_const

lemma choose_integral (p x y : I) (f : I → ℝ) :
    (∫ t, f (choose p x y t)) = (p : ℝ) * f x + (1-(p : ℝ)) * f y := by
  have ht : (fun t => f (choose p x y t)) =
      fun t => (Set.Iic p).indicator (fun _ => f x) t +
        (Set.Ioi p).indicator (fun _ => f y) t := by
    funext t
    by_cases h : t ≤ p
    · simp [choose,Set.indicator,h,not_lt.mpr h]
    · simp [choose,Set.indicator,h,lt_of_not_ge h]
  rw [ht, integral_add ((integrable_const _).indicator measurableSet_Iic)
        ((integrable_const _).indicator measurableSet_Ioi),
      integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi,
      setIntegral_const, setIntegral_const]
  simp only [smul_eq_mul,measureReal_def,unitInterval.volume_Iic,
    unitInterval.volume_Ioi, ENNReal.toReal_ofReal p.property.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2)]

noncomputable def slice (d : Die n) (f : Ω n → ℝ) (s : I) : ℝ :=
  ∫ u, f (fresh d (u,s)) ∂diceLaw n

lemma slice_int (d : Die n) {f : Ω n → ℝ} (h : Measurable f)
    (hf : ∀ u, f u ∈ Set.Icc (0:ℝ) 1) : Integrable (slice d f) volume := by
  have : IsProbabilityMeasure (diceLaw n) := prob_law n
  have hi : Integrable (fun z => f (fresh d z)) ((diceLaw n).prod volume) :=
    unit_integrable (h.comp (fresh_meas d)) fun z => hf _
  exact hi.integral_prod_right

lemma slice_mean (d : Die n) {f : Ω n → ℝ} (h : Measurable f)
    (hf : ∀ u, f u ∈ Set.Icc (0:ℝ) 1) :
    (∫ u, f u ∂diceLaw n) = ∫ s, slice d f s := by
  have : IsProbabilityMeasure (diceLaw n) := prob_law n
  have hi : Integrable (fun z => f (fresh d z)) ((diceLaw n).prod volume) :=
    unit_integrable (h.comp (fresh_meas d)) fun z => hf _
  have he := integral_map (μ := (diceLaw n).prod volume)
    (fresh_meas d).aemeasurable h.aestronglyMeasurable
  rw [fresh_law] at he
  exact he.trans (integral_prod_symm _ hi)

def withDie (d : Die n) (r : I → I) (u : Ω n) : Ω n :=
  Function.update u d (r (u d))

lemma withDie_meas (d : Die n) {r : I → I} (hr : Measurable r) :
    Measurable (withDie d r) :=
  (fresh_meas d).comp (measurable_id.prodMk (hr.comp (measurable_pi_apply d)))

lemma slice_choose (d : Die n) {f : Ω n → ℝ} (h : Measurable f)
    (hf : ∀ u, f u ∈ Set.Icc (0:ℝ) 1) (p x y : I) :
    (∫ u, f (withDie d (choose p x y) u) ∂diceLaw n) =
      (p : ℝ) * slice d f x + (1 - (p : ℝ)) * slice d f y := by
  have he := slice_mean d (h.comp (withDie_meas d (choose_meas p x y))) (fun _ => hf _)
  have hh (t : I) : slice d (f ∘ withDie d (choose p x y)) t =
      slice d f (choose p x y t) := by
    simp only [slice,Function.comp_apply,withDie,fresh,Function.update_self,Function.update_idem]
  exact he.trans ((integral_congr_ae (Filter.Eventually.of_forall hh)).trans
    (choose_integral p x y (slice d f)))


abbrev Change (n : ℕ) := Die n → I → I
def reindex (a : Change n) (u : Ω n) : Ω n := fun e => a e (u e)

lemma reindex_meas {a : Change n} (ha : ∀ d, Measurable (a d)) :
    Measurable (reindex a) :=
  measurable_pi_lambda _ fun e => (ha e).comp (measurable_pi_apply _)

lemma reindex_step (a : Change n) (d : Die n) (p x y : I) :
    reindex (Function.update a d (choose p (a d x) (a d y))) =
      reindex a ∘ withDie d (choose p x y) := by
  funext u e
  by_cases he : e = d
  · subst e
    by_cases h : u d ≤ p <;> simp [reindex,withDie,choose,h]
  · simp [reindex,withDie,Function.update_of_ne he]

theorem compress (S : Finset (Die n)) {f g : Ω n → ℝ} {b : ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (rf : ∀ u, f u ∈ Set.Icc (0:ℝ) 1) (rg : ∀ u, g u ∈ Set.Icc (0:ℝ) 1)
    (h₁ : b < ∫ u, f u ∂diceLaw n) (h₂ : b < ∫ u, g u ∂diceLaw n) :
    ∃ a : Change n, (∀ d, Measurable (a d)) ∧
      (∀ d ∈ S, ∃ p x y, y ≤ x ∧ a d = choose p x y) ∧
      (∀ d ∉ S, a d = id) ∧
      (b < ∫ u, f (reindex a u) ∂diceLaw n) ∧
      (b < ∫ u, g (reindex a u) ∂diceLaw n) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => id,fun _ => measurable_id,by simp,fun _ _ => rfl,h₁,h₂⟩
  | @insert d S hd ih =>
    obtain ⟨a,ha,hs,hid,hf',hg'⟩ := ih
    have mf := hf.comp (reindex_meas ha)
    have mg := hg.comp (reindex_meas ha)
    have sf := slice_mean d mf (fun _ => rf _)
    have sg := slice_mean d mg (fun _ => rg _)
    obtain ⟨x,y,p,hord,hx,hy⟩ := ordered_atoms
      (slice_int d mf (fun _ => rf _)) (slice_int d mg (fun _ => rg _))
      (hf'.trans_eq sf) (hg'.trans_eq sg)
    refine ⟨Function.update a d (choose p (a d x) (a d y)),?_,?_,?_,?_,?_⟩
    · intro e
      by_cases he : e = d
      · subst e
        rw [Function.update_self]
        exact choose_meas _ _ _
      · rw [Function.update_of_ne he]
        exact ha e
    · intro e he
      rcases Finset.mem_insert.mp he with heq|hh
      · subst e
        refine ⟨p,a d x,a d y,?_,Function.update_self ..⟩
        rw [hid d hd]
        exact hord
      · have hne : e ≠ d := by rintro rfl; exact hd hh
        rw [Function.update_of_ne hne]
        exact hs e hh
    · intro e he
      rw [Finset.mem_insert,not_or] at he
      rw [Function.update_of_ne he.1]
      exact hid e he.2
    · rw [reindex_step]
      exact hx.trans_eq (slice_choose d mf (fun _ => rf _) p x y).symm
    · rw [reindex_step]
      exact hy.trans_eq (slice_choose d mg (fun _ => rg _) p x y).symm


abbrev Table (n : ℕ) := (i : Fin n) → (SeenDie n i → Bool) → I

noncomputable def bprofile (p : Die n → I) (t : Table n) : Profile n :=
  fun i z => t i (fun d => if z d ≤ p d.1 then true else false)

lemma bprofile_meas (p : Die n → I) (t : Table n) (i : Fin n) :
    Measurable (bprofile p t i) := by
  have hm : Measurable (t i) := measurable_of_finite _
  refine hm.comp (measurable_pi_lambda _ fun d => ?_)
  exact Measurable.ite ((measurableSet_Iic (a := p d.1)).preimage
    (measurable_pi_apply d)) measurable_const measurable_const

theorem binary_witness {b : ℝ} (f : Profile n) (hf : ∀ i, Measurable (f i))
    (h : b < min (probAllHeads f) (probAllTails f)) :
    ∃ (p : Die n → I) (t : Table n),
      b < min (probAllHeads (bprofile p t)) (probAllTails (bprofile p t)) := by
  let F := fun i (u : Ω n) => ((f i fun d => u d.1 : I) : ℝ)
  have hm (i) : Measurable (F i) := measurable_subtype_coe.comp
    ((hf i).comp (measurable_pi_lambda _ fun d => measurable_pi_apply d.val))
  have hr (i u) : F i u ∈ Set.Icc (0:ℝ) 1 := (f i _).property
  obtain ⟨a,_,hs,_,hH,hT⟩ := compress Finset.univ
    (f := fun u => ∏ i, F i u) (g := fun u => ∏ i, (1 - F i u))
    (Finset.measurable_prod _ (fun i _ => hm i))
    (Finset.measurable_prod _ (fun i _ => measurable_const.sub (hm i)))
    (fun u => unit_prod (fun i => hr i u))
    (fun u => unit_prod (fun i =>
      ⟨sub_nonneg.mpr (hr i u).2,sub_le_self _ (hr i u).1⟩))
    (lt_min_iff.mp h).1 (lt_min_iff.mp h).2
  choose p x y hxy hh using fun d => hs d (Finset.mem_univ d)
  let t : Table n := fun i z => f i (fun d => if z d then x d.1 else y d.1)
  have eq (i) (u : Ω n) :
      bprofile p t i (fun d => u d.1) = f i (fun d => reindex a u d.1) := by
    unfold bprofile t
    congr 1
    funext d
    by_cases hd : u d.val ≤ p d.val <;> simp [reindex,hh,choose,hd]
  refine ⟨p,t,lt_min_iff.mpr ⟨?_,?_⟩⟩
  · unfold probAllHeads
    simp only [eq]
    exact hH
  · unfold probAllTails
    simp only [eq]
    exact hT

theorem binary_iff {r : ℝ} (hn : Odd n) (h5 : 5 ≤ n)
    (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hb : headScore ((n-3)/2) r (pairBias r) = tailScore ((n-3)/2) r (pairBias r)) :
    IsGreatest (groupPairsValues ((n-3)/2)) (value n) ↔
      ∀ (p : Die n → I) (t : Table n),
      min (probAllHeads (bprofile p t)) (probAllTails (bprofile p t)) ≤
        headScore ((n-3)/2) r (pairBias r) := by
  rw [remaining_iff hn h5 hr hb]
  constructor
  · exact fun h p t => h _ (bprofile_meas p t)
  · intro h f hf
    by_contra! hg
    obtain ⟨p,t,hpt⟩ := binary_witness f hf hg
    exact (not_lt.mpr (h p t)) hpt

#print axioms two_atoms
#print axioms binary_witness
#print axioms binary_iff

end BinaryReduction
end OMA.S_matching_pennies_pairwise_shared_dice
