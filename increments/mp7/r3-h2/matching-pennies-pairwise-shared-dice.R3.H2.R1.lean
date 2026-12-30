import OMAReductions.R_matching_pennies_pairwise_shared_dice_R3
import Mathlib

/-!
Liuning Peng (@Magicalliuning), with AI assistance from Antigravity and OpenAI Codex
in derivation, formalization and verification. The parent reduction is R3.
The game is due to Brice, Henzinger and Thejaswini. Wang's counterexample applies
to the earlier fair-pair formula. The refined question is due to @cole-dav and
the original Lean declarations are by @cenyejinxi.

The target is the upper bound on terminal sets with at least seven survivors.
We prove the Hall and minimum-degree conditions, exclude disconnected
seven-vertex networks, require strict expansion for independent sets
on seven vertices and classify the equality case of the degree count.

The four remaining bounds concern a binary table supported on the fixed
seven-cycle with arbitrary detached pairs, eight live internal dice on
seven vertices, nine or more live internal dice on seven vertices, and
terminal sets on at least nine vertices. For the cycle the compression
preserves both columns even when inputs from removed players are available.
The companion study of the cycle bound is at
https://github.com/Magicalliuning/matching-pennies-five-player-exact/tree/b4245f2a16bf58dd7115d4f7f516538f48cd1ee4/increments/mp7/cycle-seven
-/

namespace OMA.R_matching_pennies_pairwise_shared_dice_R3_H2_R1
open OMA.S_matching_pennies_pairwise_shared_dice
open MeasureTheory
namespace BinaryReduction

variable {n : ℕ}
private abbrev I := unitInterval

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

private abbrev Ω (n : ℕ) := Die n → unitInterval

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

private def fresh (d : Die n) (z : Ω n × unitInterval) : Ω n :=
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



private noncomputable def choose (p x y t : I) : I := if t ≤ p then x else y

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

private noncomputable def slice (d : Die n) (f : Ω n → ℝ) (s : I) : ℝ :=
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

private def withDie (d : Die n) (r : I → I) (u : Ω n) : Ω n :=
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


private abbrev Change (n : ℕ) := Die n → I → I
private def reindex (a : Change n) (u : Ω n) : Ω n := fun e => a e (u e)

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


private abbrev Table (n : ℕ) := (i : Fin n) → (SeenDie n i → Bool) → I

private noncomputable def bprofile (p : Die n → I) (t : Table n) : Profile n :=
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

end BinaryReduction
namespace BinaryReduction
open MeasureTheory
variable {n : ℕ}

private abbrev Outcome (n : ℕ) := Die n → Bool

private noncomputable def bits (p : Die n → I) (u : Ω n) : Outcome n :=
  fun d => if u d ≤ p d then true else false

private noncomputable def mass (p : Die n → I) (z : Outcome n) : ℝ :=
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

private noncomputable def headPoly (p : Die n → I) (t : Table n) : ℝ :=
  ∑ z : Outcome n, mass p z * ∏ i, (t i (fun d => z d.1) : ℝ)

private noncomputable def tailPoly (p : Die n → I) (t : Table n) : ℝ :=
  ∑ z : Outcome n, mass p z * ∏ i, (1 - (t i (fun d => z d.1) : ℝ))

lemma head_eq (p : Die n → I) (t : Table n) :
    probAllHeads (bprofile p t) = headPoly p t :=
  finite_integral p (fun z => ∏ i, (t i (fun d => z d.1) : ℝ))

lemma tail_eq (p : Die n → I) (t : Table n) :
    probAllTails (bprofile p t) = tailPoly p t :=
  finite_integral p (fun z => ∏ i, (1 - (t i (fun d => z d.1) : ℝ)))


private abbrev Param (n : ℕ) := (Die n → I) × Table n
private noncomputable def score (z : Param n) : ℝ := min (headPoly z.1 z.2) (tailPoly z.1 z.2)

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


end BinaryReduction
namespace BinaryReduction
open MeasureTheory
variable {n : ℕ}

private abbrev Global (n : ℕ) := Fin n → Ω n → I
private def Visible (q : Global n) : Prop :=
  ∀ i u v, (∀ d : Die n, i ∈ d.val → u d = v d) → q i u = q i v

private def IncOn (S : Finset (Die n)) (q : Global n) : Prop :=
  ∀ i u v, u ≤ v → (∀ d ∉ S, u d = v d) → q i u ≤ q i v

private def PureOn (S : Finset (Die n)) (q : Global n) : Prop :=
  ∀ d ∈ S, ∀ i ∈ d.val, ∀ u, q i u = 0 ∨ q i u = 1

private noncomputable def ave (d : Die n) (q : Ω n → I) (u : Ω n) : ℝ :=
  ∫ t, (q (fresh d (u,t)) : ℝ)

private noncomputable def sorted (d : Die n) (q : Global n) : Global n :=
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


private noncomputable def face (s : Bool) (a : I) : ℝ := if s then (a:ℝ) else 1-(a:ℝ)

lemma face_range (s : Bool) (a : I) : face s a ∈ Set.Icc (0:ℝ) 1 := by
  cases s
  · exact ⟨sub_nonneg.mpr a.property.2,sub_le_self _ a.property.1⟩
  · exact a.property

lemma face_meas (s : Bool) : Measurable (face s) := by
  cases s
  · exact measurable_const.sub measurable_subtype_coe
  · exact measurable_subtype_coe

private noncomputable def stepAt (r t : I) : I := if r < t then 1 else 0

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



private noncomputable def cutoff (d : Die n) (q : Ω n → I) (u : Ω n) : I :=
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


private noncomputable def eventValue (s : Bool) (q : Global n) : ℝ :=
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



end BinaryReduction
namespace BinaryReduction
open MeasureTheory
variable {n : ℕ}

private def Admissible (t : Table n) : Prop :=
  (∀ i, Monotone (t i)) ∧ (∀ i w, t i w = 0 ∨ t i w = 1)

private noncomputable def fill (i : Fin n) (x y : Ω n) (z : SeenDie n i → Bool) : Ω n :=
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


end BinaryReduction
namespace BinaryReduction.Rigidity

open MeasureTheory
variable {n : ℕ}
noncomputable section

private def prob (x : I) (b : Bool) : ℝ := if b then (x : ℝ) else 1 - (x : ℝ)

private def pin (p : Die n → I) (d : Die n) (b : Bool) : Die n → I :=
  Function.update p d (if b then 1 else 0)

private def live (p : Die n → I) : Finset (Die n) :=
  Finset.univ.filter fun d => 0 < (p d : ℝ) ∧ (p d : ℝ) < 1

lemma mem_live {p : Die n → I} {d : Die n} :
    d ∈ live p ↔ 0 < (p d : ℝ) ∧ (p d : ℝ) < 1 := by simp [live]

lemma prob_nonneg (x : I) (b : Bool) : 0 ≤ prob x b := by
  cases b
  · exact sub_nonneg.mpr x.property.2
  · exact x.property.1

lemma mass_at (p : Die n → I) (z : Outcome n) :
    mass p z = ∏ d, prob (p d) (z d) := rfl

lemma support {p : Die n → I} {z : Outcome n} :
    0 < mass p z ↔ ∀ d, 0 < prob (p d) (z d) := by
  rw [mass_at]
  constructor
  · intro h d
    refine lt_of_le_of_ne (prob_nonneg _ _) ?_
    intro he
    exact h.ne' (Finset.prod_eq_zero (Finset.mem_univ d) he.symm)
  · exact fun h => Finset.prod_pos (fun d _ => h d)

lemma mass_good (p : Die n → I) (z : Outcome n) : 0 ≤ mass p z :=
  Finset.prod_nonneg fun _ _ => prob_nonneg _ _

lemma pin_live {p : Die n → I} {d : Die n} (hd : d ∈ live p) (b : Bool) :
    (live (pin p d b)).card < (live p).card := by
  apply Finset.card_lt_card
  constructor
  · intro e he
    by_cases h : e = d
    · subst e; cases b <;> simp [pin,mem_live] at he
    · simpa only [mem_live,pin,Function.update_of_ne h] using he
  · intro h
    have hh := h hd
    cases b <;> simp [pin,mem_live] at hh

lemma difference {p : Die n → I} {x y : Outcome n}
    (hx : 0 < mass p x) (hy : 0 < mass p y) {d : Die n} (h : x d ≠ y d) :
    d ∈ live p := by
  have h1 := support.mp hx d
  have h2 := support.mp hy d
  rw [mem_live]
  cases a : x d <;> cases b : y d <;> simp [a,b,prob] at h h1 h2 ⊢ <;> constructor <;> assumption

lemma pin_mass {p : Die n → I} {x : Outcome n} (hx : 0 < mass p x) (d : Die n) :
    0 < mass (pin p d (x d)) x := by
  apply support.mpr
  intro e
  by_cases h : e = d
  · subst e; cases a : x d <;> simp [pin,prob]
  · simpa only [pin,Function.update_of_ne h] using support.mp hx e

lemma splice_mass {p : Die n → I} {x y : Outcome n}
    (hx : 0 < mass p x) (hy : 0 < mass p y) (d : Die n) :
    0 < mass p (Function.update x d (y d)) := by
  apply support.mpr
  intro e
  by_cases h : e = d
  · subst e; simpa using support.mp hy d
  · simpa only [Function.update_of_ne h] using support.mp hx e

private def avg (p : Die n → I) (g : Outcome n → ℝ) : ℝ :=
  ∑ z, mass p z * g z

lemma avg_nonneg {g : Outcome n → ℝ} (hg : ∀ z, 0 ≤ g z) (p : Die n → I) :
    0 ≤ avg p g := Finset.sum_nonneg fun z _ => mul_nonneg (mass_good p z) (hg z)

lemma avg_one (p : Die n → I) : avg p (fun _ => 1) = 1 := by
  have : IsProbabilityMeasure (diceLaw n) := by unfold diceLaw; infer_instance
  unfold avg
  rw [← finite_integral p (fun _ => 1),integral_const,probReal_univ,one_smul]

lemma avg_pos {g : Outcome n → ℝ} {p : Die n → I} (h : 0 < avg p g) :
    ∃ z, 0 < mass p z ∧ 0 < g z := by
  by_contra! hn
  apply (not_le.mpr h)
  apply Finset.sum_nonpos
  intro z _
  rcases (mass_good p z).eq_or_lt with hz|hz
  · rw [← hz,zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos hz.le (hn z hz)

lemma avg_atom {g : Outcome n → ℝ} {p : Die n → I}
    (hg : ∀ z, 0 ≤ g z) {z : Outcome n} (hz : 0 < mass p z) (h : 0 < g z) :
    0 < avg p g := by
  exact lt_of_lt_of_le (mul_pos hz h) (Finset.single_le_sum
    (f := fun y => mass p y * g y)
    (fun y _ => mul_nonneg (mass_good p y) (hg y)) (Finset.mem_univ z))

lemma avg_split (p : Die n → I) (d : Die n) (g : Outcome n → ℝ) :
    avg p g = (1-(p d : ℝ))*avg (pin p d false) g + (p d : ℝ)*avg (pin p d true) g := by
  unfold avg
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  let R := ∏ e ∈ Finset.univ.erase d, prob (p e) (z e)
  have fac (q : Die n → I) (hq : ∀ e, e ≠ d → q e = p e) :
      mass q z = prob (q d) (z d) * R := by
    rw [mass_at,← Finset.mul_prod_erase _ _ (Finset.mem_univ d)]
    congr 1
    exact Finset.prod_congr rfl fun e he => by rw [hq e (Finset.mem_erase.mp he).1]
  rw [fac p (fun _ _ => rfl),fac (pin p d false) (by intro e he; simp [pin,he]),
    fac (pin p d true) (by intro e he; simp [pin,he])]
  cases h : z d <;> simp [pin,prob] <;> ring

private abbrev Local (n : ℕ) := Fin n → Outcome n → ℝ

private structure Valid (f : Local n) : Prop where
  bound : ∀ i z, f i z ∈ Set.Icc (0:ℝ) 1
  seen : ∀ i z u, (∀ d : Die n, i ∈ d.val → z d = u d) → f i z = f i u

private def allProb (p : Die n → I) (f : Local n) := avg p (fun z => ∏ i, f i z)

private def maxSq (p : Die n → I) (f : Local n) := ∏ i, avg p (f i)

lemma all_nonneg {f : Local n} (hf : Valid f) (p : Die n → I) :
    0 ≤ allProb p f := avg_nonneg (fun _ => Finset.prod_nonneg fun i _ => (hf.bound i _).1) p

lemma unchanged {f : Local n} (hf : Valid f) (p : Die n → I) {i : Fin n}
    {d : Die n} (hd : i ∉ d.val) (b : Bool) :
    avg (pin p d b) (f i) = avg p (f i) := by
  unfold avg
  rw [← finite_integral _ (f i), ← finite_integral _ (f i)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun u => hf.seen i _ _ ?_
  intro e he
  have hne : e ≠ d := by rintro rfl; exact hd he
  simp only [bits,pin,Function.update_of_ne hne]

lemma pure_law {p : Die n → I} (he : live p = ∅) :
    ∃ z, ∀ g : Outcome n → ℝ, avg p g = g z := by
  obtain ⟨z,hz,_⟩ := avg_pos (show 0 < avg p (fun _ => 1) by rw [avg_one]; norm_num)
  refine ⟨z,fun g => ?_⟩
  calc
    avg p g = avg p (fun _ => 1) * g z := by
      unfold avg
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : 0 < mass p u
      · have eu : u = z := by
          funext d
          by_contra hn
          exact Finset.notMem_empty _ (he ▸ difference hu hz hn)
        simp [eu]
      · rw [le_antisymm (not_lt.mp hu) (mass_good p u)]
        ring
    _ = g z := by rw [avg_one,one_mul]
/-! A single affine slice preserves every equality. -/
private def ExactMix (a b x c d y r : ℝ) : Prop :=
  x^2 = a*b*r ∧ y^2 = c*d*r ∧ (a*d+b*c)*r = 2*x*y

lemma mix {a b x c d y r p q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hp : 0 < p) (hq : 0 < q)
    (hx : x^2 ≤ a*b*r) (hy : y^2 ≤ c*d*r) :
    (q*x+p*y)^2 ≤ (q*a+p*c)*(q*b+p*d)*r ∧
    ((q*x+p*y)^2 = (q*a+p*c)*(q*b+p*d)*r → ExactMix a b x c d y r) := by
  have hm : 2*x*y ≤ (a*d+b*c)*r := by
    have hu := mul_le_mul hx hy (sq_nonneg _) (mul_nonneg (mul_nonneg ha hb) hr)
    have hv : (2*x*y)^2 ≤ ((a*d+b*c)*r)^2 := by
      nlinarith only [hu,sq_nonneg ((a*d-b*c)*r)]
    exact le_of_sq_le_sq hv (by positivity)
  let X := a*b*r-x^2
  let Y := c*d*r-y^2
  let Z := (a*d+b*c)*r-2*x*y
  have hX : 0 ≤ X := sub_nonneg.mpr hx
  have hY : 0 ≤ Y := sub_nonneg.mpr hy
  have hZ : 0 ≤ Z := sub_nonneg.mpr hm
  have e : (q*a+p*c)*(q*b+p*d)*r-(q*x+p*y)^2 = q^2*X+p^2*Y+p*q*Z := by
    unfold X Y Z
    ring
  constructor
  · rw [← sub_nonneg,e]
    positivity
  · intro hh
    rw [hh,sub_self] at e
    have pX : 0 ≤ q^2*X := by positivity
    have pY : 0 ≤ p^2*Y := by positivity
    have pZ : 0 ≤ p*q*Z := by positivity
    have A : q^2*X = 0 := by linarith only [e,pX,pY,pZ]
    have B : p^2*Y = 0 := by linarith only [e,pX,pY,pZ]
    have C : p*q*Z = 0 := by linarith only [e,A,B]
    exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp A).resolve_left (by positivity))).symm,
      (sub_eq_zero.mp ((mul_eq_zero.mp B).resolve_left (by positivity))).symm,
      sub_eq_zero.mp ((mul_eq_zero.mp C).resolve_left (by positivity))⟩

lemma vanishing {a b x c d y r : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : ExactMix a b x c d y r) (hx : x=0) (hy : 0 < y) :
    a = 0 ∧ b = 0 := by
  have hcd : 0 < c*d*r := by rw [← he.2.1]; positivity
  have hc0 : c ≠ 0 := by intro h; rw [h,zero_mul,zero_mul] at hcd; exact lt_irrefl _ hcd
  have hd0 : d ≠ 0 := by intro h; rw [h,mul_zero,zero_mul] at hcd; exact lt_irrefl _ hcd
  have hr0 : r ≠ 0 := by intro h; rw [h,mul_zero] at hcd; exact lt_irrefl _ hcd
  have e := he.2.2
  rw [hx,mul_zero,zero_mul] at e
  have e' := (mul_eq_zero.mp e).resolve_right hr0
  have ad : a*d = 0 := by linarith only [e', mul_nonneg ha hd, mul_nonneg hb hc]
  have bc : b*c = 0 := by linarith only [e',ad]
  exact ⟨(mul_eq_zero.mp ad).resolve_right hd0,(mul_eq_zero.mp bc).resolve_right hc0⟩

private def Tight (p : Die n → I) (f : Local n) := (allProb p f)^2 = maxSq p f

private def Upper (p : Die n → I) (f : Local n) := (allProb p f)^2 ≤ maxSq p f

lemma one_die {f : Local n} (hf : Valid f) {p : Die n → I} {e : Die n}
    (he : e ∈ live p) (h : ∀ s, Upper (pin p e s) f) :
    Upper p f ∧ (Tight p f → ∀ s, Tight (pin p e s) f ∧
      (0 < allProb p f → allProb (pin p e s) f = 0 →
        ∀ i ∈ e.val, avg (pin p e s) (f i) = 0)) := by
  obtain ⟨i,j,hij,heq⟩ := Finset.card_eq_two.mp e.property
  let S := (Finset.univ.erase i).erase j
  let R := ∏ k ∈ S, avg p (f k)
  have hn (k : Fin n) (q : Die n → I) : 0 ≤ avg q (f k) :=
    avg_nonneg (fun z => (hf.bound k z).1) q
  have hr : 0 ≤ R := Finset.prod_nonneg fun k _ => hn _ _
  have separate (q : Die n → I) (hR : ∀ k ∈ S, avg q (f k) = avg p (f k)) :
      maxSq q f = avg q (f i)*avg q (f j)*R := by
    have hj : j ∈ Finset.univ.erase i := by simp [hij.symm]
    have hrest : R = ∏ k ∈ S, avg q (f k) :=
      Finset.prod_congr rfl fun k hk => (hR k hk).symm
    rw [hrest,mul_assoc]
    unfold S maxSq
    rw [Finset.mul_prod_erase _ (fun k => avg q (f k)) hj,Finset.mul_prod_erase _ (fun k => avg q (f k)) (Finset.mem_univ _)]
  have sep (b : Bool) :
      maxSq (pin p e b) f = avg (pin p e b) (f i)*avg (pin p e b) (f j)*R := by
    apply separate
    intro k hk
    apply unchanged hf
    rw [heq]
    simp only [S,Finset.mem_erase,Finset.mem_univ,and_true] at hk
    simp [hk.1,hk.2]
  have h' (s : Bool) := h s
  unfold Upper at h'
  simp only [sep] at h'
  have hh := mix (hn i (pin p e false)) (hn j (pin p e false))
    (hn i (pin p e true)) (hn j (pin p e true)) hr
    (mem_live.mp he).1 (sub_pos.mpr (mem_live.mp he).2) (h' false) (h' true)
  have mean : allProb p f =
      (1-(p e : ℝ))*allProb (pin p e false) f+(p e : ℝ)*allProb (pin p e true) f :=
    avg_split p e _
  constructor
  · unfold Upper
    rw [mean,separate p (fun _ _ => rfl),avg_split p e (f i),avg_split p e (f j)]
    exact hh.1
  · intro ht s
    unfold Tight at ht
    rw [mean,separate p (fun _ _ => rfl),avg_split p e (f i),avg_split p e (f j)] at ht
    have he' := hh.2 ht
    constructor
    · unfold Tight
      rw [sep]
      cases s
      · exact he'.1
      · exact he'.2.1
    · intro hp hz k hk
      rw [heq] at hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rw [mean] at hp
      cases s
      · have hy : 0 < allProb (pin p e true) f := by
          rw [hz,mul_zero,zero_add] at hp
          exact pos_of_mul_pos_right hp (p e).property.1
        have both := vanishing (hn _ _) (hn _ _) (hn _ _) (hn _ _) he' hz hy
        rcases hk with rfl|rfl
        · exact both.1
        · exact both.2
      · have hx : 0 < allProb (pin p e false) f := by
          rw [hz,mul_zero,add_zero] at hp
          exact pos_of_mul_pos_right hp (sub_nonneg.mpr (p e).property.2)
        have rev : ExactMix (avg (pin p e true) (f i)) (avg (pin p e true) (f j))
            (allProb (pin p e true) f) (avg (pin p e false) (f i))
            (avg (pin p e false) (f j)) (allProb (pin p e false) f) R := by
          refine ⟨he'.2.1,he'.1,?_⟩
          linarith only [he'.2.2]
        have both := vanishing (hn _ _) (hn _ _) (hn _ _) (hn _ _) rev hz hx
        rcases hk with rfl|rfl
        · exact both.1
        · exact both.2

theorem finite_upper {f : Local n} (hf : Valid f) (p : Die n → I) : Upper p f := by
  by_cases h : live p = ∅
  · obtain ⟨z,hz⟩ := pure_law h
    unfold Upper allProb maxSq
    simp only [hz]
    have h0 : 0 ≤ ∏ i, f i z := Finset.prod_nonneg fun i _ => (hf.bound i z).1
    have h1 : (∏ i, f i z) ≤ 1 :=
      Finset.prod_le_one (fun i _ => (hf.bound i z).1) fun i _ => (hf.bound i z).2
    nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h1)]
  · obtain ⟨d,hd⟩ := Finset.nonempty_iff_ne_empty.mpr h
    exact (one_die hf hd (fun b => finite_upper hf (pin p d b))).1
termination_by (live p).card
decreasing_by exact pin_live hd _

end
end BinaryReduction.Rigidity
namespace BinaryReduction.Pareto

open MeasureTheory
variable {n : ℕ}

lemma two_levels {f g : I → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    {b c : ℝ} (h₁ : b < ∫ x, f x) (h₂ : c < ∫ x, g x) :
    ∃ x y p : I, y ≤ x ∧ b < (p : ℝ) * f x + (1-(p : ℝ)) * f y ∧
                 c < (p : ℝ) * g x + (1-(p : ℝ)) * g y := by
  have hF := hf.sub (integrable_const b)
  have hG := hg.sub (integrable_const c)
  have he : 0 < ∫ x, (f x - b) := by
    rw [integral_sub hf (integrable_const b),integral_const,probReal_univ,one_smul]
    exact sub_pos.mpr h₁
  have he' : 0 < ∫ x, (g x - c) := by
    rw [integral_sub hg (integrable_const c),integral_const,probReal_univ,one_smul]
    exact sub_pos.mpr h₂
  obtain ⟨x,y,p,ho,hx,hy⟩ := ordered_atoms hF hG he he'
  change 0 < (p:ℝ)*(f x-b)+(1-(p:ℝ))*(f y-b) at hx
  change 0 < (p:ℝ)*(g x-c)+(1-(p:ℝ))*(g y-c) at hy
  exact ⟨x,y,p,ho,by linarith only [hx],by linarith only [hy]⟩

theorem compress_both (S : Finset (Die n)) {f g : Ω n → ℝ} {b c : ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (rf : ∀ u, f u ∈ Set.Icc (0:ℝ) 1) (rg : ∀ u, g u ∈ Set.Icc (0:ℝ) 1)
    (h₁ : b < ∫ u, f u ∂diceLaw n) (h₂ : c < ∫ u, g u ∂diceLaw n) :
    ∃ a : Change n, (∀ d, Measurable (a d)) ∧
      (∀ d ∈ S, ∃ p x y, y ≤ x ∧ a d = choose p x y) ∧
      (∀ d ∉ S, a d = id) ∧
      (b < ∫ u, f (reindex a u) ∂diceLaw n) ∧
      (c < ∫ u, g (reindex a u) ∂diceLaw n) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => id,fun _ => measurable_id,by simp,fun _ _ => rfl,h₁,h₂⟩
  | @insert d S hd ih =>
    obtain ⟨a,ha,hs,hid,hf',hg'⟩ := ih
    have mf := hf.comp (reindex_meas ha)
    have mg := hg.comp (reindex_meas ha)
    have sf := slice_mean d mf (fun _ => rf _)
    have sg := slice_mean d mg (fun _ => rg _)
    obtain ⟨x,y,p,hord,hx,hy⟩ := two_levels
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



theorem pure_both {b c : ℝ} (hn : 2 ≤ n) (f : Profile n)
    (hf : ∀ i, Measurable (f i)) (hh0 : b < probAllHeads f) (ht : c < probAllTails f) :
    ∃ (p : Die n → I) (t : Table n), Admissible t ∧ b < headPoly p t ∧ c < tailPoly p t := by
  let q : Global n := fun i u => f i (fun d => u d.1)
  have hq (i) : Measurable (q i) :=
    (hf i).comp (measurable_pi_lambda _ fun d => measurable_pi_apply d.val)
  have hv : Visible q := by
    intro i u v huv
    have e : (fun d : SeenDie n i => u d.val) = (fun d => v d.val) :=
      funext fun d => huv d.val d.property
    exact congrArg (f i) e
  obtain ⟨r,hr,vr,ir,pr,gain⟩ := sort_all Finset.univ q hq hv
  have hH : b < eventValue true r := hh0.trans_le (gain true)
  have hT : c < eventValue false r := ht.trans_le (gain false)
  obtain ⟨a,_,hs,_,hH',hT'⟩ := compress_both Finset.univ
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
  exact ⟨hH',hT'⟩


lemma both_cont :
    Continuous (fun z : Param n => headPoly z.1 z.2) ∧
    Continuous (fun z : Param n => tailPoly z.1 z.2) := by
  unfold headPoly tailPoly
  constructor
  · refine continuous_finsetSum _ fun z _ => (mass_cont z).mul ?_
    exact continuous_finsetProd _ fun i _ => response_cont i z
  · refine continuous_finsetSum _ fun z _ => (mass_cont z).mul ?_
    exact continuous_finsetProd _ fun i _ => continuous_const.sub (response_cont i z)


lemma adm_nonempty (n : ℕ) : {z : Param n | Admissible z.2}.Nonempty := by
  refine ⟨(fun _ => 0,fun _ _ => 0),?_,?_⟩
  · exact fun _ _ _ _ => le_rfl
  · exact fun _ _ => Or.inl rfl

theorem dominate (hn : 2 ≤ n) (f : Profile n) (hf : ∀ i, Measurable (f i)) :
    ∃ (p : Die n → I) (t : Table n), Admissible t ∧
      probAllHeads f ≤ headPoly p t ∧ probAllTails f ≤ tailPoly p t := by
  let margin := fun z : Param n => min (headPoly z.1 z.2 - probAllHeads f)
    (tailPoly z.1 z.2 - probAllTails f)
  have hcont : Continuous margin :=
    ((both_cont (n:=n)).1.sub continuous_const).min
      ((both_cont (n:=n)).2.sub continuous_const)
  obtain ⟨x,hx,ht⟩ := (admissible_closed n).isCompact.exists_isMaxOn
    (adm_nonempty n) hcont.continuousOn
  have hnonneg : 0 ≤ margin x := by
    by_contra! h
    obtain ⟨q,u,hu,h1,h2⟩ := pure_both (b:=margin x+probAllHeads f)
      (c:=margin x+probAllTails f) hn f hf (by linarith) (by linarith)
    have hm : margin (q,u) ≤ margin x := ht (show (q,u) ∈ {z : Param n | Admissible z.2} from hu)
    exact (not_lt.mpr hm) (lt_min_iff.mpr ⟨lt_sub_iff_add_lt.mpr h1,lt_sub_iff_add_lt.mpr h2⟩)
  obtain ⟨h1,h2⟩ := le_min_iff.mp hnonneg
  exact ⟨x.1,x.2,hx,sub_nonneg.mp h1,sub_nonneg.mp h2⟩

end BinaryReduction.Pareto
namespace BinaryReduction.Sparse
open MeasureTheory Rigidity Pareto
noncomputable section
variable {n : ℕ} {S T : Finset (Die n)} {q : Global n}

private def On (S : Finset (Die n)) (q : Global n) : Prop :=
  ∀ i x y, (∀ d∈S, x d=y d) → q i x=q i y

private def Covers (S : Finset (Die n)) : Prop := ∀ i : Fin n, ∃ d∈S, i∈d.val

lemma On.sort {d : Die n} (h : On S q) (hd : d∈S) : On S (sorted d q) := by
  intro i x y he
  have hh : ave d (q i) x=ave d (q i) y := by
    unfold ave
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun t => congrArg Subtype.val (h i _ _ ?_)
    intro e hu
    by_cases hm : e=d
    · simp [fresh,hm]
    simp [fresh,hm,he e hu]
  by_cases hi : i∈d.val
  · simp only [sorted,if_pos hi,hh,he d hd]
  simpa only [sorted,if_neg hi] using h i x y he

lemma sort_only (hm : ∀ i, Measurable (q i)) (hv : Visible q) (h : On S q) (ht : T⊆S) :
    ∃ r : Global n, (∀ i, Measurable (r i)) ∧ Visible r ∧ IncOn T r ∧
      PureOn T r ∧ On S r ∧ (∀ s, eventValue s q ≤ eventValue s r) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨q,hm,hv,?_,by simp [PureOn],h,fun _ => le_rfl⟩
    intro i u v _ he
    rw [show u=v from funext fun d => he d (Finset.notMem_empty _)]
  | @insert d T _ ih =>
    obtain ⟨hd,hu⟩ := Finset.insert_subset_iff.mp ht
    obtain ⟨r,hr,hw,hs,hp,ho,hg⟩ := ih hu
    exact ⟨sorted d r,sorted_meas d hr,sorted_visible d hw,sorted_inc d hw hs hr,
      sorted_pure d hp,ho.sort hd,fun s => (hg s).trans (sorted_gain d hr hw s)⟩

private def blank (S : Finset (Die n)) (u : Ω n) : Ω n := fun d => if d∈S then u d else 0

lemma Inc (ho : On S q) (hi : IncOn S q) (i : Fin n) : Monotone (q i) := by
  intro u v he
  have eq (z : Ω n) : q i z=q i (blank S z) := ho i z _ fun d hd => by simp [blank,hd]
  rw [eq u,eq v]
  apply hi
  · intro d
    unfold blank
    split
    · exact he d
    exact le_rfl
  intro d hd
  simp [blank,hd]

theorem approximate {a b : ℝ} (hm : ∀ i, Measurable (q i)) (hv : Visible q)
    (h : On S q) (hc : Covers S) (ha : a<eventValue true q) (hb : b<eventValue false q) :
    ∃ (p : Die n → I) (t : Table n), Admissible t ∧ (∀ d∉S, p d=0) ∧
      a<headPoly p t ∧ b<tailPoly p t := by
  obtain ⟨r,hr,vr,ir,pr,ho,hg⟩ := sort_only hm hv h (Finset.Subset.refl _)
  obtain ⟨z,_,hs,_,h1,h2⟩ := compress_both Finset.univ
    (f:=fun u => ∏ i, face true (r i u)) (g:=fun u => ∏ i, face false (r i u))
    (Finset.measurable_prod _ fun i _ => (face_meas true).comp (hr i))
    (Finset.measurable_prod _ fun i _ => (face_meas false).comp (hr i))
    (fun u => unit_prod fun i => face_range true (r i u))
    (fun u => unit_prod fun i => face_range false (r i u))
    (ha.trans_le (hg true)) (hb.trans_le (hg false))
  choose p x y hxy he using fun d => hs d (Finset.mem_univ d)
  let t : Table n := fun i v => r i (fill i x y v)
  have had : Admissible t := by
    refine ⟨fun i => (Inc ho ir i).comp (fill_mono i hxy),?_⟩
    intro i w
    obtain ⟨d,hd,hi⟩ := hc i
    exact pr d hd i hi _
  have eq (i : Fin n) (u : Ω n) :
      bprofile (blank S p) t i (fun d => u d.val) = r i (reindex z u) := by
    have h0 (v : Ω n) : r i v=r i (blank S v) := ho _ _ _ fun d hd => by simp [blank,hd]
    unfold bprofile t
    rw [h0,h0 (reindex z u)]
    apply vr
    intro d hd
    by_cases hs' : d∈S
    · by_cases hx : u d ≤ p d <;> simp [blank,hs',fill,hd,reindex,he,choose,hx]
    simp [blank,hs']
  refine ⟨blank S p,t,had,fun d hd => by simp [blank,hd],?_⟩
  rw [←head_eq,←tail_eq]
  unfold probAllHeads probAllTails
  simp only [eq]
  exact ⟨h1,h2⟩

theorem dominate (hm : ∀ i, Measurable (q i)) (hv : Visible q) (h : On S q)
    (hc : Covers S) :
    ∃ (p : Die n → I) (t : Table n), Admissible t ∧ live p⊆S ∧
      eventValue true q ≤ headPoly p t ∧ eventValue false q ≤ tailPoly p t := by
  let M := {z : Param n | Admissible z.2 ∧ ∀ d∉S, z.1 d=0}
  have hM : IsClosed M := by
    have he : M={z : Param n | Admissible z.2} ∩
        ⋂ d : Die n, ⋂ (_ : d∉S), {z : Param n | z.1 d=0} := by
      ext z
      simp [M]
    rw [he]
    exact (admissible_closed n).inter (isClosed_iInter fun d => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply d).comp continuous_fst) continuous_const)
  have hn : M.Nonempty :=
    ⟨(fun _ => 0,fun _ _ => 0),⟨fun _ _ _ _ => le_rfl,fun _ _ => .inl rfl⟩,fun _ _ => rfl⟩
  let margin := fun z : Param n =>
    min (headPoly z.1 z.2-eventValue true q) (tailPoly z.1 z.2-eventValue false q)
  have hh : Continuous margin :=
    ((both_cont (n:=n)).1.sub continuous_const).min
      ((both_cont (n:=n)).2.sub continuous_const)
  obtain ⟨z,hz,hmax⟩ := hM.isCompact.exists_isMaxOn hn hh.continuousOn
  have h0 : 0 ≤ margin z := by
    by_contra! hneg
    obtain ⟨a,t,ht,ho,hA,hB⟩ := approximate (a:=margin z+eventValue true q)
      (b:=margin z+eventValue false q) hm hv h hc (by linarith) (by linarith)
    have he := hmax (show (a,t)∈M from ⟨ht,ho⟩)
    exact (not_lt.mpr he) (lt_min_iff.mpr ⟨lt_sub_iff_add_lt.mpr hA,lt_sub_iff_add_lt.mpr hB⟩)
  obtain ⟨h1,h2⟩ := le_min_iff.mp h0
  refine ⟨z.1,z.2,hz.1,?_,sub_nonneg.mp h1,sub_nonneg.mp h2⟩
  intro d hd
  by_contra hu
  have hh' := (mem_live.mp hd).1
  rw [hz.2 d hu] at hh'
  exact (lt_irrefl (0:ℝ)) hh'

end
end BinaryReduction.Sparse
namespace BinaryReduction.Sparse
open MeasureTheory Rigidity
noncomputable section
variable {n : ℕ} {S : Finset (Die n)} {F : Local n}

lemma binary (p : Die n → I) (hf : Valid F) (hc : Covers S)
    (h : ∀ i z y, (∀ d∈S, z d=y d) → (∀ d∉live p, z d=y d) → F i z=F i y) :
    ∃ (q : Die n → I) (t : Table n), Admissible t ∧ live q⊆S ∧
      allProb p F ≤ headPoly q t ∧
      allProb p (fun i z => 1-F i z) ≤ tailPoly q t := by
  obtain ⟨x,hx,_⟩ := avg_pos (p:=p) (g:=fun _ => 1) (by rw [avg_one];exact zero_lt_one)
  let fixed (z : Outcome n) : Outcome n := fun d => if d∈live p then z d else x d
  let response (i : Fin n) (z : Outcome n) : I := ⟨F i (fixed z),hf.bound i _⟩
  let g (i : Fin n) (u : Ω n) := response i (bits p u)
  have hm (i : Fin n) : Measurable (g i) := by
    have hw : Measurable (response i) := measurable_of_finite _
    exact hw.comp (measurable_pi_lambda _ fun d =>
      Measurable.ite ((measurableSet_Iic (a:=p d)).preimage (measurable_pi_apply d))
        measurable_const measurable_const)
  have hv : Visible g := by
    intro i u v he
    apply Subtype.ext
    apply hf.seen
    intro d hd
    simp [fixed,bits,he d hd]
  have ho : On S g := by
    intro i u v he
    apply Subtype.ext
    apply h
    · intro d hd; simp [fixed,bits,he d hd]
    intro d hd; simp [fixed,hd]
  obtain ⟨q,t,ht,hq,hH,hT⟩ := dominate hm hv ho hc
  have eq (b : Bool) : eventValue b g =
      avg p (fun z => ∏ i, face b (⟨F i z,hf.bound i z⟩ : I)) := by
    unfold eventValue g
    rw [finite_integral p (fun z => ∏ i, face b (response i z))]
    apply Finset.sum_congr rfl
    intro z _
    rcases (mass_good p z).eq_or_lt with hz|hz
    · rw [←hz,zero_mul,zero_mul]
    have hu : fixed z=z := by
      funext d
      by_cases hd : d∈live p
      · simp [fixed,hd]
      have he : x d=z d := Classical.byContradiction fun hn => hd (difference hx hz hn)
      simp [fixed,hd,he]
    simp only [response,hu]
  rw [eq true] at hH
  rw [eq false] at hT
  exact ⟨q,t,ht,hq,hH,hT⟩

end
end BinaryReduction.Sparse
namespace SignedPair
open BinaryReduction BinaryReduction.Rigidity
noncomputable section
variable {n : ℕ} {S : Finset (Fin n)} {i j : Fin n}

private def row (t : Table n) (i : Fin n) (z : Outcome n) : ℝ :=
  (t i fun d => z d.val : I)

private def unanimous (t : Table n) (S : Finset (Fin n)) (b : Bool) (z : Outcome n) :=
  ∏ i ∈ S, face b (t i fun d => z d.val)

private def col (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (b : Bool) :=
  avg p (unanimous t S b)

private def spin (x : ℝ) := 2*x-1
private def disagree (x y : ℝ) := x*(1-y)+(1-x)*y

private def drift (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (b : Bool)
    (i j : Fin n) :=
  avg p (fun z => unanimous t S b z * (spin (row t i z)+spin (row t j z)))

private def mismatch (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (b : Bool)
    (i j : Fin n) :=
  avg p (fun z => unanimous t S b z * disagree (row t i z) (row t j z))

lemma col_nn (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (b : Bool) :
    0≤col p t S b :=
  avg_nonneg (fun _ => Finset.prod_nonneg fun _ _ => (face_range _ _).1) p

lemma col_mono (p : Die n → I) (t : Table n) {A : Finset (Fin n)}
    (hu : A ⊆ S) (b : Bool) : col p t S b ≤ col p t A b := by
  unfold col unanimous avg
  apply Finset.sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ (mass_good _ _)
  dsimp only
  rw [←Finset.prod_sdiff hu]
  exact mul_le_of_le_one_left (Finset.prod_nonneg (fun _ _ => (face_range _ _).1))
    (Finset.prod_le_one (fun _ _ => (face_range _ _).1) (fun _ _ => (face_range _ _).2))

lemma pair_row (t : Table n) (hij : i≠j) (hi : i∉S) (hj : j∉S)
    (b : Bool) (z : Outcome n) :
    unanimous t (insert i (insert j S)) b z =
      face b (t i fun d => z d.val) * face b (t j fun d => z d.val) * unanimous t S b z := by
  rw [unanimous,Finset.prod_insert (by simp [hij,hi]),Finset.prod_insert hj,←mul_assoc]
  rfl

lemma identity (p : Die n → I) (t : Table n) (hij : i≠j) (hi : i∉S) (hj : j∉S)
    (b : Bool) :
    4*col p t (insert i (insert j S)) b =
      2*col p t S b-2*mismatch p t S b i j+
        (if b then (1:ℝ) else -1)*drift p t S b i j := by
  unfold col drift mismatch avg
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [pair_row t hij hi hj]
  cases b <;> simp only [row,spin,disagree,face,Bool.false_eq_true,↓reduceIte] <;> ring

/-- S is the remaining team. No quotients are needed. -/
private def passes (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (i j : Fin n) : Prop :=
  drift p t S true i j*col p t S false - drift p t S false i j*col p t S true ≤
    2*(mismatch p t S true i j*col p t S false + mismatch p t S false i j*col p t S true)

lemma ratio {H T U V : ℝ} (hh : H∈Set.Icc (0:ℝ) U) (ht : T∈Set.Icc (0:ℝ) V) :
    H*V+T*U≤U*V ↔ ∃ a : I, H≤(a:ℝ)*U ∧ T≤(1-(a:ℝ))*V := by
  constructor
  · intro h
    rcases (hh.1.trans hh.2).eq_or_lt with h0|h0
    · refine ⟨0,?_,?_⟩ <;> simp <;> linarith only [hh.2,h0,ht.2]
    let a : I := ⟨H/U,div_nonneg hh.1 h0.le,(div_le_one h0).mpr hh.2⟩
    have ha : (a:ℝ)*U=H := div_mul_cancel₀ _ h0.ne'
    refine ⟨a,ha.ge,?_⟩
    apply le_of_mul_le_mul_right _ h0
    linarith only [h,congrArg (fun x => x*V) ha]
  rintro ⟨a,h1,h2⟩
  linarith only [mul_le_mul_of_nonneg_right h1 (ht.1.trans ht.2),
    mul_le_mul_of_nonneg_right h2 (hh.1.trans hh.2)]

theorem passes_iff (p : Die n → I) (t : Table n) (hij : i≠j) (hi : i∉S) (hj : j∉S) :
    passes p t S i j ↔ ∃ a : I, ∀ b : Bool,
      col p t (insert i (insert j S)) b ≤ prob a b*col p t S b := by
  have hu : S ⊆ insert i (insert j S) :=
    (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have h (b : Bool) : col p t (insert i (insert j S)) b∈Set.Icc (0:ℝ) (col p t S b) :=
    ⟨col_nn _ _ _ _,col_mono p t hu b⟩
  have h1 := identity p t hij hi hj true
  have h2 := identity p t hij hi hj false
  simp only [Bool.false_eq_true,↓reduceIte] at h1 h2
  have h3 := congrArg (fun x => x*col p t S false) h1
  have h4 := congrArg (fun x => x*col p t S true) h2
  unfold passes
  rw [show (∃ a : I, ∀ b : Bool, col p t (insert i (insert j S)) b ≤ prob a b*col p t S b) ↔
    (∃ a : I, col p t (insert i (insert j S)) true≤(a:ℝ)*col p t S true ∧
      col p t (insert i (insert j S)) false≤(1-(a:ℝ))*col p t S false) from by
      exact exists_congr fun _ => ⟨fun h => ⟨h true,h false⟩,fun h b => by
        cases b;exact h.2;exact h.1⟩,←ratio (h true) (h false)]
  constructor <;> intro he <;> linarith only [he,h3,h4]

private def product (p : Die n → I) (t : Table n) (S : Finset (Fin n)) :=
  2^S.card*(col p t S true*col p t S false)

theorem product_step (p : Die n → I) (t : Table n) (hij : i≠j) (hi : i∉S) (hj : j∉S)
    (hp : passes p t S i j) :
    product p t (insert i (insert j S)) ≤ product p t S := by
  obtain ⟨a,ha⟩ := (passes_iff p t hij hi hj).mp hp
  have hh := mul_le_mul (ha true) (ha false) (col_nn _ _ _ _)
    ((col_nn _ _ _ _).trans (ha true))
  change _≤(a:ℝ)*_ *((1-(a:ℝ))*_) at hh
  unfold product
  rw [Finset.card_insert_of_notMem (by simp [hij,hi]),Finset.card_insert_of_notMem hj,
    pow_succ,pow_succ]
  have hu : 4*(col p t (insert i (insert j S)) true*col p t (insert i (insert j S)) false)
      ≤ col p t S true*col p t S false := by
    linarith only [hh,mul_nonneg (sq_nonneg (2*(a:ℝ)-1))
      (mul_nonneg (col_nn p t S true) (col_nn p t S false))]
  linarith only [mul_le_mul_of_nonneg_left hu (show 0≤(2:ℝ)^S.card by positivity)]

end

end SignedPair
namespace SignedPair
open BinaryReduction BinaryReduction.Rigidity MeasureTheory
noncomputable section
variable {n : ℕ} {S : Finset (Fin n)}

lemma tangent (k : ℕ) {x z : ℝ} (hx : 0≤x) (hz : 0≤z) :
    x^k*(((k:ℝ)+1)*z-k*x)≤z^(k+1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ z (k+1),pow_succ x k]
    linarith only [mul_le_mul_of_nonneg_right ih hz,
      mul_nonneg (mul_nonneg (by positivity : (0:ℝ)≤k+1) (pow_nonneg hx k)) (sq_nonneg (z-x))]

theorem equalize (a c : I) (k : ℕ) :
    ∃ u : I, ∀ b : Bool, (prob a b)^k*prob c b ≤ (prob u b)^(k+1) := by
  let u : I := ⟨((k:ℝ)*a+c)/(k+1),
    div_nonneg (add_nonneg (mul_nonneg (by positivity) a.property.1) c.property.1) (by positivity),
    (div_le_one (by positivity : (0:ℝ)<k+1)).mpr (by
      linarith only [mul_le_of_le_one_right (by positivity : (0:ℝ)≤k) a.property.2,c.property.2])⟩
  have he : ((k:ℝ)+1)*u=k*a+c := mul_div_cancel₀ _ (by positivity)
  refine ⟨u,fun b => ?_⟩
  have hh : ((k:ℝ)+1)*prob u b-k*prob a b=prob c b := by
    cases b <;> simp only [prob,Bool.false_eq_true,↓reduceIte] <;> linarith only [he]
  exact hh ▸ tangent k (prob_nonneg a b) (prob_nonneg u b)

private def terminal (p : Die n → I) (t : Table n) (S : Finset (Fin n)) : Prop :=
  ∀ (i j : Fin n) (A : Finset (Fin n)), i≠j → i∉A → j∉A →
    S=insert i (insert j A) → ¬passes p t A i j

end
end SignedPair

namespace Information
open BinaryReduction SignedPair
noncomputable section
private def floorPay {n : ℕ} (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (k : ℕ) (r : ℝ) : ℝ :=
  min (r ^ k * col p t S true) ((1 - r) ^ k * col p t S false)
end
end Information
namespace HallSparse
open BinaryReduction BinaryReduction.Rigidity SignedPair Information
noncomputable section

private def liveIn {n : ℕ} (p : Die n → I) (S : Finset (Fin n)) : Finset (Die n) :=
  (live p).filter fun d => d.val ⊆ S

private def Adj {n : ℕ} (p : Die n → I) (i j : Fin n) : Prop :=
  ∃ d ∈ live p, i ∈ d.val ∧ j ∈ d.val ∧ i ≠ j

private def adjSet {n : ℕ} (p : Die n → I) (S : Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  by
    classical
    exact S.filter fun j => Adj p i j

lemma mem_adjSet {n : ℕ} {p : Die n → I} {S : Finset (Fin n)} {i j : Fin n} :
    j ∈ adjSet p S i ↔ j ∈ S ∧ Adj p i j := by
  classical
  simp [adjSet]

lemma die_pair_eq {n : ℕ} {d : Die n} {i j : Fin n}
    (hi : i ∈ d.val) (hj : j ∈ d.val) (hij : i ≠ j) :
    d.val = {i, j} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · rw [d.property, Finset.card_pair hij]

lemma die_inj_pair {n : ℕ} {d e : Die n} {i j : Fin n}
    (hi : i ∈ d.val) (hj : j ∈ d.val) (hi' : i ∈ e.val) (hj' : j ∈ e.val) (hij : i ≠ j) :
    d = e :=
  Subtype.ext ((die_pair_eq hi hj hij).trans (die_pair_eq hi' hj' hij).symm)

lemma Adj.symm {n : ℕ} {p : Die n → I} {i j : Fin n} (h : Adj p i j) : Adj p j i := by
  obtain ⟨d, hd, hi, hj, hij⟩ := h
  exact ⟨d, hd, hj, hi, hij.symm⟩

lemma Adj.ne {n : ℕ} {p : Die n → I} {i j : Fin n} (h : Adj p i j) : i ≠ j := by
  obtain ⟨_, _, _, _, hij⟩ := h
  exact hij

/-- General-n two-sided Finner bound for any subset S. -/
theorem col_sq_le_prod {n : ℕ} (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (b : Bool) :
    (col p t S b) ^ 2 ≤ ∏ i ∈ S, avg p (fun z => face b (t i fun d => z d.val)) := by
  let F : Local n := fun i z => if i ∈ S then face b (t i fun d => z d.val) else 1
  have hF : Valid F := by
    refine ⟨?_, ?_⟩
    · intro i z
      dsimp only [F]
      split
      · exact face_range _ _
      · exact ⟨zero_le_one, le_rfl⟩
    · intro i z u h
      dsimp only [F]
      split
      · congr 2
        funext d
        exact h d.val d.property
      · rfl
  have h1 (z : Outcome n) : (∏ i, F i z) = unanimous t S b z := by
    unfold F unanimous
    rw [← Finset.prod_filter]
    simp
  have h2 (i : Fin n) : avg p (F i) =
      if i ∈ S then avg p (fun z => face b (t i fun d => z d.val)) else 1 := by
    by_cases hi : i ∈ S <;> simp [F, hi, avg_one]
  have h := finite_upper hF p
  unfold Upper allProb maxSq at h
  simp only [h1, h2] at h
  rw [← Finset.prod_filter] at h
  simpa [col] using h

lemma avg_face_compl {n : ℕ} (p : Die n → I) (t : Table n) (i : Fin n) :
    avg p (fun z => face false (t i fun d => z d.val)) =
      1 - avg p (fun z => face true (t i fun d => z d.val)) := by
  have he : (fun z : Outcome n => face false (t i fun d => z d.val)) =
      fun z => 1 - face true (t i fun d => z d.val) := by
    funext z; simp [face]
  rw [he]
  unfold avg
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  have h1 : ∑ z, mass p z = 1 := by simpa [avg] using avg_one p
  rw [h1]

lemma avg_face_range {n : ℕ} (p : Die n → I) (t : Table n) (b : Bool) (i : Fin n) :
    avg p (fun z => face b (t i fun d => z d.val)) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨avg_nonneg (fun _ => (face_range _ _).1) p, ?_⟩
  have hle : avg p (fun z => face b (t i fun d => z d.val)) ≤ avg p (fun _ => 1) := by
    apply Finset.sum_le_sum
    intro z _
    exact mul_le_mul_of_nonneg_left (face_range _ _).2 (mass_good p z)
  rwa [avg_one] at hle

theorem col_mul_le {n : ℕ} (p : Die n → I) (t : Table n) (S : Finset (Fin n)) :
    col p t S true * col p t S false ≤ (1 / 2 : ℝ) ^ S.card := by
  have hh := mul_le_mul (col_sq_le_prod p t S true) (col_sq_le_prod p t S false)
    (sq_nonneg _) (Finset.prod_nonneg fun _ _ => avg_nonneg (fun _ => (face_range _ _).1) p)
  rw [← mul_pow, ← Finset.prod_mul_distrib] at hh
  have hl (i : Fin n) (_ : i ∈ S) :
      avg p (fun z => face true (t i fun d => z d.val)) *
      avg p (fun z => face false (t i fun d => z d.val)) ≤ 1 / 4 := by
    rw [avg_face_compl]
    linarith only [sq_nonneg (2 * avg p (fun z => face true (t i fun d => z d.val)) - 1)]
  have hu := hh.trans (Finset.prod_le_prod (fun _ _ =>
    mul_nonneg (avg_nonneg (fun _ => (face_range _ _).1) p)
      (avg_nonneg (fun _ => (face_range _ _).1) p)) hl)
  rw [Finset.prod_const] at hu
  apply le_of_sq_le_sq _ (by positivity)
  calc
    (col p t S true * col p t S false) ^ 2 ≤ (1 / 4 : ℝ) ^ S.card := hu
    _ = ((1 / 2 : ℝ) ^ S.card) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

private def ReadsSet {n : ℕ} (A : Finset (Fin n)) (g : Outcome n → ℝ) : Prop :=
  ∀ z u : Outcome n, (∀ d : Die n, (∃ i ∈ A, i ∈ d.val) → z d = u d) → g z = g u

lemma reads_pin_avg {n : ℕ} {A : Finset (Fin n)} {g : Outcome n → ℝ}
    (hg : ReadsSet A g) (p : Die n → I) {d : Die n} (hd : Disjoint A d.val) (b : Bool) :
    avg (pin p d b) g = avg p g := by
  unfold avg
  rw [← finite_integral _ g, ← finite_integral _ g]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun u => hg _ _ ?_
  intro e ⟨i, hiA, hie⟩
  have hne : e ≠ d := fun h => Finset.disjoint_left.mp hd hiA (h ▸ hie)
  simp only [bits, pin, Function.update_of_ne hne]

lemma avg_scale {n : ℕ} (p : Die n → I) (c : ℝ) (g : Outcome n → ℝ) :
    avg p (fun z => c * g z) = c * avg p g := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- Exact independence for a live-independent set I separated from R. -/
theorem indep_avg {n : ℕ} (p : Die n → I) {I R : Finset (Fin n)}
    (hIR : Disjoint I R)
    (hII : ∀ i ∈ I, ∀ j ∈ I, ¬ Adj p i j)
    (hI_R : ∀ i ∈ I, ∀ r ∈ R, ¬ Adj p i r)
    (f : Fin n → Outcome n → ℝ)
    (hf : ∀ i ∈ I, ReadsSet {i} (f i))
    {g : Outcome n → ℝ} (hg : ReadsSet R g) :
    avg p (fun z => (∏ i ∈ I, f i z) * g z) =
      (∏ i ∈ I, avg p (f i)) * avg p g := by
  by_cases h0 : live p = ∅
  · obtain ⟨z, hz⟩ := pure_law h0
    simp only [hz]
  obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr h0
  have pin_II (b : Bool) : ∀ i ∈ I, ∀ j ∈ I, ¬ Adj (pin p d b) i j := by
    intro i hi j hj ⟨e, he, hie, hje, hij⟩
    have he' : e ∈ live p := by
      by_cases hed : e = d
      · subst e; cases b <;> simp [pin, mem_live] at he
      · simpa [pin, mem_live, Function.update_of_ne hed] using he
    exact hII i hi j hj ⟨e, he', hie, hje, hij⟩
  have pin_IR (b : Bool) : ∀ i ∈ I, ∀ r ∈ R, ¬ Adj (pin p d b) i r := by
    intro i hi r hr ⟨e, he, hie, hre, hir⟩
    have he' : e ∈ live p := by
      by_cases hed : e = d
      · subst e; cases b <;> simp [pin, mem_live] at he
      · simpa [pin, mem_live, Function.update_of_ne hed] using he
    exact hI_R i hi r hr ⟨e, he', hie, hre, hir⟩
  have hIH (b : Bool) := indep_avg (pin p d b) hIR (pin_II b) (pin_IR b) f hf hg
  rw [avg_split p d]
  rw [hIH false, hIH true]
  by_cases hex : ∃ i ∈ I, i ∈ d.val
  · obtain ⟨i₀, hi₀, hid⟩ := hex
    have hother (j : Fin n) (hj : j ∈ I) (hjne : j ≠ i₀) (b : Bool) :
        avg (pin p d b) (f j) = avg p (f j) := by
      apply reads_pin_avg (hf j hj)
      apply Finset.disjoint_singleton_left.mpr
      intro hjd
      exact hII i₀ hi₀ j hj ⟨d, hd, hid, hjd, hjne.symm⟩
    have hgd (b : Bool) : avg (pin p d b) g = avg p g := by
      apply reads_pin_avg hg
      apply Finset.disjoint_left.mpr
      intro r hr hrd
      have hne : i₀ ≠ r := fun heq => Finset.disjoint_left.mp hIR hi₀ (heq ▸ hr)
      exact hI_R i₀ hi₀ r hr ⟨d, hd, hid, hrd, hne⟩
    have hsplit (b : Bool) :
        ∏ i ∈ I, avg (pin p d b) (f i) =
          avg (pin p d b) (f i₀) * ∏ j ∈ I.erase i₀, avg p (f j) := by
      rw [← Finset.mul_prod_erase I (fun i => avg (pin p d b) (f i)) hi₀]
      congr 1
      exact Finset.prod_congr rfl fun j hj => hother j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1 b
    rw [hsplit false, hsplit true, hgd false, hgd true]
    rw [← Finset.mul_prod_erase I (fun i => avg p (f i)) hi₀, avg_split p d (f i₀)]
    ring
  · push Not at hex
    have hall (i : Fin n) (hi : i ∈ I) (b : Bool) :
        avg (pin p d b) (f i) = avg p (f i) :=
      reads_pin_avg (hf i hi) p (Finset.disjoint_singleton_left.mpr (hex i hi)) b
    have hpf (b : Bool) : ∏ i ∈ I, avg (pin p d b) (f i) = ∏ i ∈ I, avg p (f i) :=
      Finset.prod_congr rfl fun i hi => hall i hi b
    rw [hpf false, hpf true, avg_split p d g]
    ring
termination_by (live p).card
decreasing_by all_goals exact pin_live hd _

/-- A Hall violation inside S: an independent set I in live p whose
live neighborhood inside S is contained in a strictly smaller set U. -/
private def HasHallViolation {n : ℕ} (p : Die n → I) (S : Finset (Fin n)) : Prop :=
  ∃ (I U : Finset (Fin n)), I ⊆ S ∧ U ⊆ S ∧ Disjoint I U ∧ U.card < I.card ∧
    (∀ i ∈ I, ∀ j ∈ I, ¬ Adj p i j) ∧
    (∀ i ∈ I, ∀ r ∈ S, Adj p i r → r ∈ U)

private def HallFree {n : ℕ} (p : Die n → I) (S : Finset (Fin n)) : Prop :=
  ¬ HasHallViolation p S

lemma hall_col_mul_le {n : ℕ} (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hh : HasHallViolation p S) :
    col p t S true * col p t S false ≤ (1 / 2 : ℝ) ^ (S.card + 1) := by
  obtain ⟨I, U, hIS, hUS, hIU, hcard, hII, hNU⟩ := hh
  let R := S \ (I ∪ U)
  have hIR : Disjoint I R := by
    apply Finset.disjoint_left.mpr
    intro i hi hR
    exact (Finset.mem_sdiff.mp hR).2 (Finset.mem_union_left U hi)
  have hI_R : ∀ i ∈ I, ∀ r ∈ R, ¬ Adj p i r := by
    intro i hi r hr hadj
    exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_right I (hNU i hi r (Finset.mem_sdiff.mp hr).1 hadj))
  have hsub : I ∪ R ⊆ S := Finset.union_subset hIS Finset.sdiff_subset
  have hcol (b : Bool) :
      col p t S b ≤ (∏ i ∈ I, avg p (fun z => face b (t i fun d => z d.val))) * col p t R b := by
    have h1 : col p t S b ≤ col p t (I ∪ R) b := col_mono p t hsub b
    refine h1.trans_eq ?_
    unfold col
    have he (z : Outcome n) : unanimous t (I ∪ R) b z =
        (∏ i ∈ I, face b (t i fun d => z d.val)) * unanimous t R b z := by
      unfold unanimous
      exact Finset.prod_union hIR
    rw [show unanimous t (I ∪ R) b = fun z =>
        (∏ i ∈ I, face b (t i fun d => z d.val)) * unanimous t R b z from funext he]
    apply indep_avg p hIR hII hI_R
    · intro i _ z u hz
      exact congrArg (face b) (congrArg (t i) (funext fun d =>
        hz d.val ⟨i, Finset.mem_singleton_self i, d.property⟩))
    · intro z u hz
      unfold unanimous
      apply Finset.prod_congr rfl
      intro r hr
      exact congrArg (face b) (congrArg (t r) (funext fun d =>
        hz d.val ⟨r, hr, d.property⟩))
  have hprod := mul_le_mul (hcol true) (hcol false) (col_nn p t S false)
    (mul_nonneg (Finset.prod_nonneg fun _ _ => avg_nonneg (fun _ => (face_range _ _).1) p) (col_nn p t R true))
  have hI_bound :
      (∏ i ∈ I, avg p (fun z => face true (t i fun d => z d.val))) *
      (∏ i ∈ I, avg p (fun z => face false (t i fun d => z d.val))) ≤ (1 / 4 : ℝ) ^ I.card := by
    rw [← Finset.prod_mul_distrib]
    have hle (i : Fin n) (_ : i ∈ I) :
        avg p (fun z => face true (t i fun d => z d.val)) *
        avg p (fun z => face false (t i fun d => z d.val)) ≤ 1 / 4 := by
      rw [avg_face_compl]
      linarith only [sq_nonneg (2 * avg p (fun z => face true (t i fun d => z d.val)) - 1)]
    exact (Finset.prod_le_prod (fun _ _ =>
      mul_nonneg (avg_nonneg (fun _ => (face_range _ _).1) p)
        (avg_nonneg (fun _ => (face_range _ _).1) p)) hle).trans_eq (Finset.prod_const _)
  have hR_bound : col p t R true * col p t R false ≤ (1 / 2 : ℝ) ^ R.card := col_mul_le p t R
  have hcard_eq : S.card = I.card + U.card + R.card := by
    have hu : (I ∪ U).card = I.card + U.card := Finset.card_union_of_disjoint hIU
    have hs : R.card + (I ∪ U).card = S.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.union_subset hIS hUS)
    omega
  calc
    col p t S true * col p t S false
      ≤ ((∏ i ∈ I, avg p (fun z => face true (t i fun d => z d.val))) *
         (∏ i ∈ I, avg p (fun z => face false (t i fun d => z d.val)))) *
        (col p t R true * col p t R false) := by linarith only [hprod]
    _ ≤ (1 / 4 : ℝ) ^ I.card * (1 / 2 : ℝ) ^ R.card :=
      mul_le_mul hI_bound hR_bound (mul_nonneg (col_nn _ _ _ _) (col_nn _ _ _ _)) (by positivity)
    _ = (1 / 2 : ℝ) ^ (2 * I.card + R.card) := by
      rw [pow_add, pow_mul]
      norm_num
    _ ≤ (1 / 2 : ℝ) ^ (S.card + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem hall_floor_sq_le {n k : ℕ} (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hn : n = S.card + 2 * k) (a : I) (hh : HasHallViolation p S) :
    (floorPay p t S k a) ^ 2 ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  have ha1 : (a : ℝ) * (1 - (a : ℝ)) ≤ 1 / 4 := by
    linarith only [sq_nonneg (2 * (a : ℝ) - 1)]
  have hak : (a : ℝ) ^ k * (1 - (a : ℝ)) ^ k ≤ (1 / 4 : ℝ) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg a.property.1 (sub_nonneg.mpr a.property.2)) ha1 k
  have h1 : floorPay p t S k a ≤ (a : ℝ) ^ k * col p t S true := min_le_left _ _
  have h2 : floorPay p t S k a ≤ (1 - (a : ℝ)) ^ k * col p t S false := min_le_right _ _
  have hf0 : 0 ≤ floorPay p t S k a :=
    le_min (mul_nonneg (pow_nonneg a.property.1 k) (col_nn _ _ _ _))
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr a.property.2) k) (col_nn _ _ _ _))
  calc
    (floorPay p t S k a) ^ 2 = floorPay p t S k a * floorPay p t S k a := sq _
    _ ≤ ((a : ℝ) ^ k * col p t S true) * ((1 - (a : ℝ)) ^ k * col p t S false) :=
      mul_le_mul h1 h2 hf0 (mul_nonneg (pow_nonneg a.property.1 k) (col_nn _ _ _ _))
    _ = ((a : ℝ) ^ k * (1 - (a : ℝ)) ^ k) * (col p t S true * col p t S false) := by ring
    _ ≤ (1 / 4 : ℝ) ^ k * (1 / 2 : ℝ) ^ (S.card + 1) :=
      mul_le_mul hak (hall_col_mul_le p t hh)
        (mul_nonneg (col_nn _ _ _ _) (col_nn _ _ _ _)) (by positivity)
    _ = (1 / 2 : ℝ) ^ (n + 1) := by
      have h4 : (1 / 4 : ℝ) ^ k = (1 / 2 : ℝ) ^ (2 * k) := by rw [pow_mul]; norm_num
      rw [h4, ← pow_add]
      congr 1
      omega

/-- Explicit rational lower bound (7/27) * 2^(-m) in groupPairsValues m. -/
theorem seven_twenty_seven_mem (m : ℕ) :
    (7 / 27 : ℝ) * (1 / 2 : ℝ) ^ m ∈ groupPairsValues m := by
  refine ⟨1 / 3, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  norm_num


theorem hall_lt_threshold {n k : ℕ} (ho : Odd n) (hn : 3 ≤ n)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (a : I) (hh : HasHallViolation p S) :
    floorPay p t S k a < (7 / 27 : ℝ) * (1 / 2 : ℝ) ^ ((n - 3) / 2) := by
  obtain ⟨m, rfl⟩ := ho
  have hm : (2 * m + 1 - 3) / 2 = m - 1 := by omega
  rw [hm]
  have hsq : (floorPay p t S k a) ^ 2 < ((7 / 27 : ℝ) * (1 / 2 : ℝ) ^ (m - 1)) ^ 2 := by
    have h1 := hall_floor_sq_le p t hs a hh
    have h2 : (1 / 2 : ℝ) ^ (2 * m + 1 + 1) = (1 / 16 : ℝ) * ((1 / 2 : ℝ) ^ (m - 1)) ^ 2 := by
      rw [← pow_mul, show (m - 1) * 2 = 2 * m - 2 by omega]
      rw [show (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ 4 by norm_num, ← pow_add]
      congr 1
      omega
    have h3 : (1 / 16 : ℝ) < (7 / 27 : ℝ) ^ 2 := by norm_num
    have h4 : 0 < ((1 / 2 : ℝ) ^ (m - 1)) ^ 2 := by positivity
    rw [mul_pow]
    linarith only [h1, h2, mul_lt_mul_of_pos_right h3 h4]
  by_contra! hge
  have h0 : 0 ≤ (7 / 27 : ℝ) * (1 / 2 : ℝ) ^ (m - 1) := by positivity
  linarith only [hsq, pow_le_pow_left₀ h0 hge 2]


theorem hall_free_of_ge {n k : ℕ} (ho : Odd n) (hn : 3 ≤ n)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (a : I)
    (hge : (7 / 27 : ℝ) * (1 / 2 : ℝ) ^ ((n - 3) / 2) ≤ floorPay p t S k a) :
    HallFree p S :=
  fun hh => (hall_lt_threshold ho hn p t hs a hh).not_ge hge

theorem size_one_lt {n k : ℕ} (ho : Odd n) (hn : 3 ≤ n)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (h1 : S.card = 1) (a : I) :
    floorPay p t S k a < (7 / 27 : ℝ) * (1 / 2 : ℝ) ^ ((n - 3) / 2) := by
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
  apply hall_lt_threshold ho hn p t hs a
  refine ⟨{v}, ∅, Finset.Subset.refl _, Finset.empty_subset _, by simp, by simp, ?_, ?_⟩
  · intro i hi j hj hadj
    simp only [Finset.mem_singleton] at hi hj
    exact hadj.ne (hi.trans hj.symm)
  · intro i hi r hr hadj
    simp only [Finset.mem_singleton] at hi hr
    exact (hadj.ne (hi.trans hr.symm)).elim

/-- Handshaking lemma for live edges inside S. -/
lemma sum_deg_eq_two_edges {n : ℕ} (p : Die n → I) (S : Finset (Fin n)) :
    ∑ i ∈ S, (adjSet p S i).card = 2 * (liveIn p S).card := by
  have he (i : Fin n) (hi : i ∈ S) :
      (adjSet p S i).card = ((liveIn p S).filter fun d => i ∈ d.val).card := by
    apply Finset.card_bij (fun j hj => Classical.choose (mem_adjSet.mp hj).2)
    · intro j hj
      have hj' := mem_adjSet.mp hj
      obtain ⟨hd, h1, h2, hne⟩ := Classical.choose_spec hj'.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hd, ?_⟩, h1⟩
      rw [die_pair_eq h1 h2 hne]
      exact Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj'.1)
    · intro j₁ hj₁ j₂ hj₂ hdeq
      have h1' := mem_adjSet.mp hj₁
      have h2' := mem_adjSet.mp hj₂
      obtain ⟨_, a1, b1, n1⟩ := Classical.choose_spec h1'.2
      obtain ⟨_, a2, b2, n2⟩ := Classical.choose_spec h2'.2
      rw [← hdeq] at a2 b2
      have hpair := (die_pair_eq a1 b1 n1).symm.trans (die_pair_eq a2 b2 n2)
      have hm : j₁ ∈ ({i, j₂} : Finset (Fin n)) := by
        rw [← hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.resolve_left n1.symm
    · intro d hd
      obtain ⟨hdS, hid⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdl, hdsub⟩ := Finset.mem_filter.mp hdS
      obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne (show 1 < d.val.card by rw [d.property]; decide) i
      have hjS : j ∈ S := hdsub hj
      have hadj : Adj p i j := ⟨d, hdl, hid, hj, hji.symm⟩
      refine ⟨j, mem_adjSet.mpr ⟨hjS, hadj⟩, ?_⟩
      obtain ⟨_, a1, b1, n1⟩ := Classical.choose_spec hadj
      exact die_inj_pair a1 b1 hid hj n1
  calc
    ∑ i ∈ S, (adjSet p S i).card
      = ∑ i ∈ S, ((liveIn p S).filter fun d => i ∈ d.val).card := Finset.sum_congr rfl he
    _ = ∑ i ∈ S, ∑ d ∈ liveIn p S, (if i ∈ d.val then (1 : ℕ) else 0) := by
        apply Finset.sum_congr rfl; intro i _; rw [Finset.card_filter]
    _ = ∑ d ∈ liveIn p S, ∑ i ∈ S, (if i ∈ d.val then (1 : ℕ) else 0) := Finset.sum_comm
    _ = ∑ d ∈ liveIn p S, 2 := by
        apply Finset.sum_congr rfl
        intro d hd
        have hsub := (Finset.mem_filter.mp hd).2
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub, d.property]
    _ = 2 * (liveIn p S).card := by simp [mul_comm]

/-- Structure of K_3 + m' K_2 inside S under live p. -/
private def TriMatch {n : ℕ} (p : Die n → I) (S : Finset (Fin n)) : Prop :=
  ∃ T : Finset (Fin n), T ⊆ S ∧ T.card = 3 ∧
    (∀ i ∈ T, ∀ j ∈ T, i ≠ j → Adj p i j) ∧
    (∀ i ∈ T, ∀ j ∈ S \ T, ¬ Adj p i j) ∧
    (∀ x ∈ S \ T, (adjSet p S x).card = 1)

lemma HallFree.deg_pos {n : ℕ} {p : Die n → I} {S : Finset (Fin n)}
    (hh : HallFree p S) {v : Fin n} (hv : v ∈ S) : 1 ≤ (adjSet p S v).card := by
  by_contra! h0
  have he : (adjSet p S v).card = 0 := by omega
  apply hh
  refine ⟨{v}, ∅, Finset.singleton_subset_iff.mpr hv, Finset.empty_subset _, by simp, by simp, ?_, ?_⟩
  · intro i hi j hj hadj
    simp only [Finset.mem_singleton] at hi hj
    exact hadj.ne (hi.trans hj.symm)
  · intro i hi r hr hadj
    simp only [Finset.mem_singleton] at hi
    subst i
    have hm : r ∈ adjSet p S v := mem_adjSet.mpr ⟨hr, hadj⟩
    exact ((Finset.card_pos.mpr ⟨r, hm⟩).ne' he).elim

lemma HallFree.no_shared_leaf {n : ℕ} {p : Die n → I} {S : Finset (Fin n)}
    (hh : HallFree p S) {x y v : Fin n}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (dx : (adjSet p S x).card = 1) (dy : (adjSet p S y).card = 1)
    (hxv : Adj p x v) (hyv : Adj p y v) (hv : v ∈ S) : False := by
  have hx_eq : adjSet p S x = {v} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.singleton_subset_iff.mpr (mem_adjSet.mpr ⟨hv, hxv⟩)
    · rw [dx, Finset.card_singleton]
  have hy_eq : adjSet p S y = {v} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.singleton_subset_iff.mpr (mem_adjSet.mpr ⟨hv, hyv⟩)
    · rw [dy, Finset.card_singleton]
  have hnotxy : ¬ Adj p x y := by
    intro h
    have hm : y ∈ adjSet p S x := mem_adjSet.mpr ⟨hy, h⟩
    rw [hx_eq, Finset.mem_singleton] at hm
    exact hyv.ne (hm ▸ rfl)
  apply hh
  refine ⟨{x, y}, {v},
    Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy),
    Finset.singleton_subset_iff.mpr hv,
    ?_, by rw [Finset.card_pair hxy, Finset.card_singleton]; omega, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro a ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    subst a
    rcases ha with rfl | rfl
    · exact hxv.ne rfl
    · exact hyv.ne rfl
  · intro i hi j hj hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact hadj.ne rfl
    · exact hnotxy hadj
    · exact hnotxy hadj.symm
    · exact hadj.ne rfl
  · intro i hi r hr hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with he | he <;> rw [he] at hadj
    · have hm : r ∈ adjSet p S x := mem_adjSet.mpr ⟨hr, hadj⟩
      rwa [hx_eq] at hm
    · have hm : r ∈ adjSet p S y := mem_adjSet.mpr ⟨hr, hadj⟩
      rwa [hy_eq] at hm

/-- For every odd team S of size 2m'+3, Hall-freeness forces at least m'+3 live
edges inside S, and equality forces S to be a triangle plus m' disjoint edges. -/
theorem odd_sparse_classify {n m' : ℕ} (p : Die n → I) (S : Finset (Fin n))
    (hS : S.card = 2 * m' + 3) (hh : HallFree p S)
    (he : (liveIn p S).card ≤ m' + 3) :
    (liveIn p S).card = m' + 3 ∧ TriMatch p S := by
  classical
  let V1 := S.filter fun v => (adjSet p S v).card = 1
  let V2 := S.filter fun v => 2 ≤ (adjSet p S v).card
  have hpart : V1 ∪ V2 = S := by
    ext v
    simp only [Finset.mem_union, V1, V2, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hv
      have hd := hh.deg_pos hv
      by_cases h1 : (adjSet p S v).card = 1
      · exact .inl ⟨hv, h1⟩
      · exact .inr ⟨hv, by omega⟩
  have hdisj : Disjoint V1 V2 := by
    apply Finset.disjoint_left.mpr
    intro v h1 h2
    have a1 := (Finset.mem_filter.mp h1).2
    have a2 := (Finset.mem_filter.mp h2).2
    omega
  have hsum_card : V1.card + V2.card = 2 * m' + 3 := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart, hS]
  have hsum_deg := sum_deg_eq_two_edges p S
  have hlow : V1.card + 2 * V2.card ≤ ∑ v ∈ S, (adjSet p S v).card := by
    have hsplit : ∑ v ∈ S, (adjSet p S v).card =
        ∑ v ∈ V1, (adjSet p S v).card + ∑ v ∈ V2, (adjSet p S v).card := by
      rw [← Finset.sum_union hdisj, hpart]
    rw [hsplit]
    have s1 : ∑ v ∈ V1, (adjSet p S v).card = V1.card := by
      calc
        ∑ v ∈ V1, (adjSet p S v).card = ∑ _v ∈ V1, 1 :=
          Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
        _ = V1.card := by simp
    have s2 : 2 * V2.card ≤ ∑ v ∈ V2, (adjSet p S v).card := by
      calc
        2 * V2.card = ∑ _v ∈ V2, 2 := by simp [mul_comm]
        _ ≤ ∑ v ∈ V2, (adjSet p S v).card :=
          Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
    omega
  have hV2_le : V2.card ≤ 3 := by omega
  let L := V1.filter fun x => ∃ v ∈ V2, Adj p x v
  let M := V1 \ L
  have hLM_card : L.card + M.card = V1.card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hL_le : L.card ≤ V2.card := by
    have hcard_le := Finset.card_le_card_of_injOn
      (f := fun x => if hx : ∃ v ∈ V2, Adj p x v then Classical.choose hx else x)
      (s := L) (t := V2)
      (by
        intro x hx
        have hxl := (Finset.mem_filter.mp hx).2
        simpa [dif_pos hxl] using (Classical.choose_spec hxl).1)
      (by
        intro x₁ hx₁ x₂ hx₂ heq
        have h1f := Finset.mem_filter.mp hx₁
        have h2f := Finset.mem_filter.mp hx₂
        have h1v := Classical.choose_spec h1f.2
        have h2v := Classical.choose_spec h2f.2
        simp only [dif_pos h1f.2, dif_pos h2f.2] at heq
        by_contra hne
        exact hh.no_shared_leaf (Finset.mem_filter.mp h1f.1).1 (Finset.mem_filter.mp h2f.1).1
          hne (Finset.mem_filter.mp h1f.1).2 (Finset.mem_filter.mp h2f.1).2
          h1v.2 (heq ▸ h2v.2) (Finset.mem_filter.mp h1v.1).1)
    exact hcard_le
  -- M is a 1-regular graph, so M.card is even.
  have hM_even : Even M.card := by
    have hM_deg (x : Fin n) (hx : x ∈ M) : ∃ y ∈ M, x ≠ y ∧ Adj p x y := by
      have hxV1 := (Finset.mem_sdiff.mp hx).1
      have hxnotL := (Finset.mem_sdiff.mp hx).2
      have dx := (Finset.mem_filter.mp hxV1).2
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp dx
      have hy_mem : y ∈ adjSet p S x := by rw [hy]; simp
      obtain ⟨hyS, hxy⟩ := mem_adjSet.mp hy_mem
      have hyV1 : y ∈ V1 := by
        rw [← hpart] at hyS
        rcases Finset.mem_union.mp hyS with h | h
        · exact h
        · exact (hxnotL (Finset.mem_filter.mpr ⟨hxV1, y, h, hxy⟩)).elim
      have dy := (Finset.mem_filter.mp hyV1).2
      have hy_eq : adjSet p S y = {x} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · exact Finset.singleton_subset_iff.mpr (mem_adjSet.mpr ⟨(Finset.mem_filter.mp hxV1).1, hxy.symm⟩)
        · rw [dy, Finset.card_singleton]
      have hyM : y ∈ M := Finset.mem_sdiff.mpr ⟨hyV1, fun hyL => by
        obtain ⟨v, hv, hyv⟩ := (Finset.mem_filter.mp hyL).2
        have hvm : v ∈ adjSet p S y := mem_adjSet.mpr ⟨(Finset.mem_filter.mp hv).1, hyv⟩
        rw [hy_eq, Finset.mem_singleton] at hvm
        exact Finset.disjoint_left.mp hdisj hxV1 (hvm ▸ hv)⟩
      exact ⟨y, hyM, hxy.ne, hxy⟩
    let nbr (x : Fin n) : Fin n :=
      if hx : ∃ y ∈ M, x ≠ y ∧ Adj p x y then Classical.choose hx else x
    have hnbr_in {x : Fin n} (hx : x ∈ M) : nbr x ∈ M ∧ x ≠ nbr x ∧ Adj p x (nbr x) := by
      simpa [nbr, dif_pos (hM_deg x hx)] using Classical.choose_spec (hM_deg x hx)
    have hsumM : ∑ x ∈ M, (adjSet p M x).card = 2 * (liveIn p M).card := sum_deg_eq_two_edges p M
    have hdeg1 (x : Fin n) (hx : x ∈ M) : (adjSet p M x).card = 1 := by
      obtain ⟨hyM, _, hadj⟩ := hnbr_in hx
      have hsub : adjSet p M x ⊆ adjSet p S x := by
        intro a ha
        have ha' := mem_adjSet.mp ha
        exact mem_adjSet.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp ha'.1).1).1, ha'.2⟩
      have hpos : 1 ≤ (adjSet p M x).card :=
        Finset.card_pos.mpr ⟨nbr x, mem_adjSet.mpr ⟨hyM, hadj⟩⟩
      have hle : (adjSet p M x).card ≤ 1 :=
        (Finset.card_le_card hsub).trans_eq (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
      omega
    have h1 : ∑ x ∈ M, (adjSet p M x).card = M.card := by
      calc
        ∑ x ∈ M, (adjSet p M x).card = ∑ _x ∈ M, 1 := Finset.sum_congr rfl hdeg1
        _ = M.card := by simp
    exact ⟨(liveIn p M).card, by omega⟩
  have hL_V2_odd : Odd (L.card + V2.card) := by
    obtain ⟨q, hq⟩ := hM_even
    exact ⟨m' + 1 - q, by omega⟩
  -- Only V2.card = 3 is possible.
  have hV2_card : V2.card = 3 := by
    by_contra hne
    rcases (show V2.card = 0 ∨ V2.card = 1 ∨ V2.card = 2 by omega) with h0 | h1 | h2
    · rw [h0] at hL_le hL_V2_odd
      obtain ⟨q, hq⟩ := hL_V2_odd
      omega
    · have hL0 : L.card = 0 := by
        rw [h1] at hL_le hL_V2_odd
        obtain ⟨q, hq⟩ := hL_V2_odd
        omega
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
      have hvV2 : v ∈ V2 := by rw [hv]; simp
      have hsub : adjSet p S v = ∅ := by
        ext u
        simp only [Finset.notMem_empty, iff_false]
        intro hu
        obtain ⟨huS, hadj⟩ := mem_adjSet.mp hu
        rw [← hpart] at huS
        rcases Finset.mem_union.mp huS with hu1 | hu2
        · have huL : u ∈ L := Finset.mem_filter.mpr ⟨hu1, v, hvV2, hadj.symm⟩
          exact (Finset.card_pos.mpr ⟨u, huL⟩).ne' hL0
        · rw [hv, Finset.mem_singleton] at hu2
          exact hadj.ne hu2.symm
      have dv := (Finset.mem_filter.mp hvV2).2
      rw [hsub, Finset.card_empty] at dv
      omega
    · have hL1 : L.card = 1 := by
        rw [h2] at hL_le hL_V2_odd
        obtain ⟨q, hq⟩ := hL_V2_odd
        omega
      obtain ⟨x, hxL⟩ := Finset.card_eq_one.mp hL1
      obtain ⟨u, w, huw, hV2eq⟩ := Finset.card_eq_two.mp h2
      have hxV2 : ∃ v ∈ V2, Adj p x v := (Finset.mem_filter.mp (by rw [hxL]; simp : x ∈ L)).2
      obtain ⟨v₀, hv₀, hxv₀⟩ := hxV2
      rw [hV2eq, Finset.mem_insert, Finset.mem_singleton] at hv₀
      have hbad (a b : Fin n) (hab : a ≠ b) (hV : V2 = {a, b}) (hxb : Adj p x b) : False := by
        have haV2 : a ∈ V2 := by rw [hV]; simp
        have hsub : adjSet p S a ⊆ {b} := by
          intro r hr
          obtain ⟨hrS, har⟩ := mem_adjSet.mp hr
          rw [← hpart] at hrS
          rcases Finset.mem_union.mp hrS with hr1 | hr2
          · have hrL : r ∈ L := Finset.mem_filter.mpr ⟨hr1, a, haV2, har.symm⟩
            rw [hxL, Finset.mem_singleton] at hrL
            subst r
            have dx := (Finset.mem_filter.mp (Finset.mem_filter.mp (by rw [hxL]; simp : x ∈ L)).1).2
            have hxe : adjSet p S x = {b} := by
              symm
              apply Finset.eq_of_subset_of_card_le
              · exact Finset.singleton_subset_iff.mpr
                  (mem_adjSet.mpr ⟨(Finset.mem_filter.mp (by rw [hV]; simp : b ∈ V2)).1, hxb⟩)
              · rw [dx, Finset.card_singleton]
            have ham : a ∈ adjSet p S x := mem_adjSet.mpr ⟨(Finset.mem_filter.mp haV2).1, har.symm⟩
            rw [hxe, Finset.mem_singleton] at ham
            exact (hab ham).elim
          · rw [hV, Finset.mem_insert, Finset.mem_singleton] at hr2
            exact Finset.mem_singleton.mpr (hr2.resolve_left har.ne.symm)
        have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton b)
        have da := (Finset.mem_filter.mp haV2).2
        omega
      rcases hv₀ with hv_eq | hv_eq
      · rw [hv_eq] at hxv₀
        exact hbad w u huw.symm (by rw [hV2eq, Finset.pair_comm]) hxv₀
      · rw [hv_eq] at hxv₀
        exact hbad u w huw hV2eq hxv₀
  -- Now V2.card = 3 forces exact equality on edge count and degree 2 on V2.
  have he_eq : (liveIn p S).card = m' + 3 := by omega
  have hdeg2 (v : Fin n) (hv : v ∈ V2) : (adjSet p S v).card = 2 := by
    have hsum2 : ∑ x ∈ V2, (adjSet p S x).card = 6 := by
      have s1 : ∑ x ∈ V1, (adjSet p S x).card = V1.card := by
        calc
          ∑ x ∈ V1, (adjSet p S x).card = ∑ _x ∈ V1, 1 :=
            Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
          _ = V1.card := by simp
      have hsplit : ∑ x ∈ S, (adjSet p S x).card =
          ∑ x ∈ V1, (adjSet p S x).card + ∑ x ∈ V2, (adjSet p S x).card := by
        rw [← Finset.sum_union hdisj, hpart]
      omega
    by_contra hne
    have hgt : 3 ≤ (adjSet p S v).card := by
      have := (Finset.mem_filter.mp hv).2; omega
    have hrest : 2 * (V2.erase v).card ≤ ∑ x ∈ V2.erase v, (adjSet p S x).card := by
      calc
        2 * (V2.erase v).card = ∑ _x ∈ V2.erase v, 2 := by simp [mul_comm]
        _ ≤ ∑ x ∈ V2.erase v, (adjSet p S x).card :=
          Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
    rw [Finset.card_erase_of_mem hv, hV2_card] at hrest
    rw [← Finset.add_sum_erase V2 (fun x => (adjSet p S x).card) hv] at hsum2
    omega
  -- Show L.card = 0 (since L.card = 2 yields a P_5 Hall violation {a, v, b} with N = {u, w}).
  have hL0 : L.card = 0 := by
    have hL_cases : L.card = 0 ∨ L.card = 2 := by
      rw [hV2_card] at hL_le hL_V2_odd
      obtain ⟨q, hq⟩ := hL_V2_odd
      omega
    rcases hL_cases with h0 | h2
    · exact h0
    obtain ⟨a, b, hab, hLeq⟩ := Finset.card_eq_two.mp h2
    have haL : a ∈ L := by rw [hLeq]; simp
    have hbL : b ∈ L := by rw [hLeq]; simp
    obtain ⟨u, huV2, hau⟩ := (Finset.mem_filter.mp haL).2
    obtain ⟨w, hwV2, hbw⟩ := (Finset.mem_filter.mp hbL).2
    have huw : u ≠ w := fun heq =>
      hh.no_shared_leaf (Finset.mem_filter.mp (Finset.mem_filter.mp haL).1).1
        (Finset.mem_filter.mp (Finset.mem_filter.mp hbL).1).1 hab
        (Finset.mem_filter.mp (Finset.mem_filter.mp haL).1).2
        (Finset.mem_filter.mp (Finset.mem_filter.mp hbL).1).2
        hau (heq ▸ hbw) (Finset.mem_filter.mp huV2).1
    have hrem : (V2.erase u |>.erase w).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huw.symm, hwV2⟩),
        Finset.card_erase_of_mem huV2, hV2_card]
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hrem
    have hv_mem : v ∈ (V2.erase u).erase w := by rw [hv_eq]; simp
    have hvw : v ≠ w := (Finset.mem_erase.mp hv_mem).1
    have hvu : v ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hv_mem).2).1
    have hvV2 : v ∈ V2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv_mem).2).2
    have hV2eq : V2 = {u, v, w} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset huV2 (Finset.insert_subset hvV2 (Finset.singleton_subset_iff.mpr hwV2))
      · rw [hV2_card, Finset.card_insert_of_notMem (by simp [hvu.symm, huw]),
          Finset.card_pair hvw]
    have ha_nbr : adjSet p S a = {u} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.singleton_subset_iff.mpr (mem_adjSet.mpr ⟨(Finset.mem_filter.mp huV2).1, hau⟩)
      · rw [(Finset.mem_filter.mp (Finset.mem_filter.mp haL).1).2, Finset.card_singleton]
    have hb_nbr : adjSet p S b = {w} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.singleton_subset_iff.mpr (mem_adjSet.mpr ⟨(Finset.mem_filter.mp hwV2).1, hbw⟩)
      · rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hbL).1).2, Finset.card_singleton]
    have hv_sub : adjSet p S v ⊆ {u, w} := by
      intro r hr
      obtain ⟨hrS, hvr⟩ := mem_adjSet.mp hr
      rw [← hpart] at hrS
      rcases Finset.mem_union.mp hrS with hr1 | hr2
      · have hrL : r ∈ L := Finset.mem_filter.mpr ⟨hr1, v, hvV2, hvr.symm⟩
        rw [hLeq, Finset.mem_insert, Finset.mem_singleton] at hrL
        rcases hrL with hr_eq | hr_eq
        · rw [hr_eq] at hvr
          have hm : v ∈ adjSet p S a := mem_adjSet.mpr ⟨(Finset.mem_filter.mp hvV2).1, hvr.symm⟩
          rw [ha_nbr, Finset.mem_singleton] at hm
          exact (hvu hm).elim
        · rw [hr_eq] at hvr
          have hm : v ∈ adjSet p S b := mem_adjSet.mpr ⟨(Finset.mem_filter.mp hvV2).1, hvr.symm⟩
          rw [hb_nbr, Finset.mem_singleton] at hm
          exact (hvw hm).elim
      · rw [hV2eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr2
        rcases hr2 with rfl | rfl | rfl
        · simp
        · exact (hvr.ne rfl).elim
        · simp
    have hne_av : a ≠ v := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp haL).1 (h ▸ hvV2)
    have hne_bv : b ≠ v := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hbL).1 (h ▸ hvV2)
    have hne_au : a ≠ u := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp haL).1 (h ▸ huV2)
    have hne_aw : a ≠ w := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp haL).1 (h ▸ hwV2)
    have hne_bu : b ≠ u := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hbL).1 (h ▸ huV2)
    have hne_bw : b ≠ w := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hbL).1 (h ▸ hwV2)
    have hnav : ¬ Adj p a v := fun h => by
      have hm : v ∈ adjSet p S a := mem_adjSet.mpr ⟨(Finset.mem_filter.mp hvV2).1, h⟩
      rw [ha_nbr, Finset.mem_singleton] at hm
      exact hvu hm
    have hnab : ¬ Adj p a b := fun h => by
      have hm : b ∈ adjSet p S a := mem_adjSet.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hbL).1).1, h⟩
      rw [ha_nbr, Finset.mem_singleton] at hm
      exact hne_bu hm
    have hnbv : ¬ Adj p b v := fun h => by
      have hm : v ∈ adjSet p S b := mem_adjSet.mpr ⟨(Finset.mem_filter.mp hvV2).1, h⟩
      rw [hb_nbr, Finset.mem_singleton] at hm
      exact hvw hm
    exfalso
    apply hh
    refine ⟨{a, v, b}, {u, w}, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.insert_subset (Finset.mem_filter.mp (Finset.mem_filter.mp haL).1).1
        (Finset.insert_subset (Finset.mem_filter.mp hvV2).1
          (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hbL).1).1))
    · exact Finset.insert_subset (Finset.mem_filter.mp huV2).1
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hwV2).1)
    · apply Finset.disjoint_left.mpr
      intro r hr1 hr2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr1 hr2
      rcases hr1 with rfl | rfl | rfl <;> rcases hr2 with rfl | rfl
      · exact hne_au rfl
      · exact hne_aw rfl
      · exact hvu rfl
      · exact hvw rfl
      · exact hne_bu rfl
      · exact hne_bw rfl
    · have hI3 : ({a, v, b} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_av, hab]), Finset.card_pair hne_bv.symm]
      rw [hI3, Finset.card_pair huw]
      omega
    · intro i hi j hj hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
      · exact hadj.ne rfl
      · exact hnav hadj
      · exact hnab hadj
      · exact hnav hadj.symm
      · exact hadj.ne rfl
      · exact hnbv hadj.symm
      · exact hnab hadj.symm
      · exact hnbv hadj
      · exact hadj.ne rfl
    · intro i hi r hr hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with he_i | he_i | he_i <;> rw [he_i] at hadj
      · have hm : r ∈ adjSet p S a := mem_adjSet.mpr ⟨hr, hadj⟩
        rw [ha_nbr, Finset.mem_singleton] at hm; simp [hm]
      · exact hv_sub (mem_adjSet.mpr ⟨hr, hadj⟩)
      · have hm : r ∈ adjSet p S b := mem_adjSet.mpr ⟨hr, hadj⟩
        rw [hb_nbr, Finset.mem_singleton] at hm; simp [hm]
  -- L = ∅ gives TriMatch with T = V2.
  refine ⟨he_eq, V2, Finset.filter_subset _ _, hV2_card, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    have hsub : adjSet p S i ⊆ V2.erase i := by
      intro r hr
      obtain ⟨hrS, hir⟩ := mem_adjSet.mp hr
      rw [← hpart] at hrS
      rcases Finset.mem_union.mp hrS with hr1 | hr2
      · have hrL : r ∈ L := Finset.mem_filter.mpr ⟨hr1, i, hi, hir.symm⟩
        exact ((Finset.card_pos.mpr ⟨r, hrL⟩).ne' hL0).elim
      · exact Finset.mem_erase.mpr ⟨hir.ne.symm, hr2⟩
    have heq : adjSet p S i = V2.erase i :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hdeg2 i hi, Finset.card_erase_of_mem hi, hV2_card])
    have hm : j ∈ adjSet p S i := by rw [heq]; exact Finset.mem_erase.mpr ⟨hij.symm, hj⟩
    exact (mem_adjSet.mp hm).2
  · intro i hi j hj hadj
    obtain ⟨hjS, hjn⟩ := Finset.mem_sdiff.mp hj
    rw [← hpart, Finset.mem_union] at hjS
    have hj1 : j ∈ V1 := hjS.resolve_right hjn
    have hjL : j ∈ L := Finset.mem_filter.mpr ⟨hj1, i, hi, hadj.symm⟩
    exact (Finset.card_pos.mpr ⟨j, hjL⟩).ne' hL0
  · intro x hx
    obtain ⟨hxS, hxn⟩ := Finset.mem_sdiff.mp hx
    rw [← hpart, Finset.mem_union] at hxS
    exact (Finset.mem_filter.mp (hxS.resolve_right hxn)).2

theorem liveIn_card_ge {n m' : ℕ} (p : Die n → I) (S : Finset (Fin n))
    (hS : S.card = 2 * m' + 3) (hh : HallFree p S) :
    m' + 3 ≤ (liveIn p S).card := by
  by_contra! hlt
  have he := (odd_sparse_classify p S hS hh (by omega)).1
  omega

end
end HallSparse

namespace TriMatch
open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse
noncomputable section

private lemma cube_amgm {a b c s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : s ^ 3 ≤ a * b * c) : 3 * s ≤ a + b + c := by
  have hd : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
    have h1 := mul_nonneg (sq_nonneg (a - b)) hc
    have h2 := mul_nonneg (sq_nonneg (a + b - 2 * c)) (show 0 ≤ 4 * a + 4 * b + c by positivity)
    nlinarith only [h1, h2]
  by_contra! ht
  have hlt := pow_lt_pow_left₀ ht (by positivity) (by decide : 3 ≠ 0)
  nlinarith only [hlt, h, hd]

/-! ## 1. Elementary scalar domination inequalities -/

lemma pair_prod_le_tri {y w : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1,
      y * w ≤ r ^ 3 ∧ (1 - y) * (1 - w) ≤ (1 - r) ^ 2 * (1 + 2 * r) := by
  have hyw0 : 0 ≤ y * w := mul_nonneg hy.1 hw.1
  have hyw1 : y * w ≤ 1 := mul_le_one₀ hy.2 hw.1 hw.2
  let u : ℝ := (y * w) ^ (1 / 6 : ℝ)
  have hu0 : 0 ≤ u := Real.rpow_nonneg hyw0 _
  have hu1 : u ≤ 1 := Real.rpow_le_one hyw0 hyw1 (by norm_num)
  have hu6 : u ^ 6 = y * w := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hyw0]
    norm_num
  have hu3 : u ^ 3 = Real.sqrt (y * w) := by
    symm
    apply (Real.sqrt_eq_iff_eq_sq hyw0 (by positivity)).mpr
    linarith only [hu6, show (u ^ 3) ^ 2 = u ^ 6 by ring]
  let r : ℝ := u ^ 2
  have hr0 : 0 ≤ r := sq_nonneg u
  have hr1 : r ≤ 1 := by nlinarith only [hu0, hu1]
  refine ⟨r, ⟨hr0, hr1⟩, ?_, ?_⟩
  · have : r ^ 3 = y * w := by dsimp [r]; linarith only [hu6, show (u ^ 2) ^ 3 = u ^ 6 by ring]
    exact this.ge
  · have ham : 2 * Real.sqrt (y * w) ≤ y + w := by
      have hsq : 0 ≤ (Real.sqrt y - Real.sqrt w) ^ 2 := sq_nonneg _
      have hs : Real.sqrt y * Real.sqrt w = Real.sqrt (y * w) := (Real.sqrt_mul hy.1 w).symm
      nlinarith only [hsq, hs, Real.sq_sqrt hy.1, Real.sq_sqrt hw.1]
    have h1 : (1 - y) * (1 - w) ≤ (1 - u ^ 3) ^ 2 := by
      rw [hu3]
      nlinarith only [ham, Real.sq_sqrt hyw0]
    have h2 : (1 - u ^ 3) ^ 2 ≤ (1 - r) ^ 2 * (1 + 2 * r) := by
      dsimp [r]
      have hfact : (1 - u ^ 2) ^ 2 * (1 + 2 * u ^ 2) - (1 - u ^ 3) ^ 2 =
          u ^ 3 * (u - 1) ^ 2 * (u + 2) := by ring
      have hnn : 0 ≤ u ^ 3 * (u - 1) ^ 2 * (u + 2) := by positivity
      linarith only [hfact, hnn]
    exact h1.trans h2

lemma and3_le_tri {x y z : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1,
      x * y * z ≤ r ^ 3 ∧ 1 - x * y - x * z - y * z + 2 * x * y * z ≤ (1 - r) ^ 2 * (1 + 2 * r) := by
  have h0 : 0 ≤ x * y * z := mul_nonneg (mul_nonneg hx.1 hy.1) hz.1
  have h1 : x * y * z ≤ 1 := mul_le_one₀ (mul_le_one₀ hx.2 hy.1 hy.2) hz.1 hz.2
  let r : ℝ := (x * y * z) ^ (1 / 3 : ℝ)
  have hr0 : 0 ≤ r := Real.rpow_nonneg h0 _
  have hr1 : r ≤ 1 := Real.rpow_le_one h0 h1 (by norm_num)
  have hr3 : r ^ 3 = x * y * z := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  have hsq : (r ^ 2) ^ 3 = (x * y) * (x * z) * (y * z) := by
    have : (r ^ 2) ^ 3 = (r ^ 3) ^ 2 := by ring
    rw [this, hr3]
    ring
  have hg := cube_amgm (mul_nonneg hx.1 hy.1) (mul_nonneg hx.1 hz.1) (mul_nonneg hy.1 hz.1) hsq.le
  refine ⟨r, ⟨hr0, hr1⟩, hr3.ge, ?_⟩
  linarith only [hg, hr3]

/-! ## 2. Classification of monotone 2-input Boolean functions & 3-player Pareto bound -/

private lemma mono_bool2_cases (g : Bool → Bool → Bool)
    (hm : ∀ a a' b b' : Bool, (a = true → a' = true) → (b = true → b' = true) →
      g a b = true → g a' b' = true) :
    (∀ a b, g a b = false) ∨ (∀ a b, g a b = true) ∨
    (∀ a b, g a b = a) ∨ (∀ a b, g a b = b) ∨
    (∀ a b, g a b = (a && b)) ∨ (∀ a b, g a b = (a || b)) := by
  have h00_01 := hm false false false true (fun h => h) (fun h => by cases h)
  have h00_10 := hm false true false false (fun h => by cases h) (fun h => h)
  have h01_11 := hm false true true true (fun h => by cases h) (fun h => h)
  have h10_11 := hm true true false true (fun h => h) (fun h => by cases h)
  cases g00 : g false false <;> cases g01 : g false true <;>
    cases g10 : g true false <;> cases g11 : g true true
  · exact .inl fun a b => by cases a <;> cases b <;> assumption
  · exact .inr (.inr (.inr (.inr (.inl fun a b => by cases a <;> cases b <;> simp [g00, g01, g10, g11]))))
  · exact False.elim (by simpa [g10, g11] using h10_11)
  · exact .inr (.inr (.inl fun a b => by cases a <;> cases b <;> simp [g00, g01, g10, g11]))
  · exact False.elim (by simpa [g01, g11] using h01_11)
  · exact .inr (.inr (.inr (.inl fun a b => by cases a <;> cases b <;> simp [g00, g01, g10, g11])))
  · exact False.elim (by simpa [g01, g11] using h01_11)
  · exact .inr (.inr (.inr (.inr (.inr fun a b => by cases a <;> cases b <;> simp [g00, g01, g10, g11]))))
  · exact False.elim (by simpa [g00, g01] using h00_01)
  · exact False.elim (by simpa [g00, g01] using h00_01)
  · exact False.elim (by simpa [g00, g01] using h00_01)
  · exact False.elim (by simpa [g00, g01] using h00_01)
  · exact False.elim (by simpa [g00, g10] using h00_10)
  · exact False.elim (by simpa [g00, g10] using h00_10)
  · exact False.elim (by simpa [g10, g11] using h10_11)
  · exact .inr (.inl fun a b => by cases a <;> cases b <;> simp [g00, g01, g10, g11])

private def d0 : Die 3 := ⟨{1, 2}, by decide⟩
private def d1 : Die 3 := ⟨{0, 2}, by decide⟩
private def d2 : Die 3 := ⟨{0, 1}, by decide⟩

private lemma die3_cases (d : Die 3) : d = d0 ∨ d = d1 ∨ d = d2 := by
  obtain ⟨s, hs⟩ := d
  have hmem : s ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩
  have hlist : (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{1, 2}, {0, 2}, {0, 1}} := by decide
  rw [hlist] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

private def out3 (b0 b1 b2 : Bool) : Outcome 3 :=
  fun d => if d = d0 then b0 else if d = d1 then b1 else b2

private lemma sum_outcome3 (F : Outcome 3 → ℝ) :
    ∑ z : Outcome 3, F z =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, F (out3 b0 b1 b2) := by
  let e : Bool × Bool × Bool ≃ Outcome 3 :=
    { toFun := fun t => out3 t.1 t.2.1 t.2.2
      invFun := fun z => (z d0, z d1, z d2)
      left_inv := fun ⟨b0, b1, b2⟩ => by
        have h10 : d1 ≠ d0 := by decide
        have h20 : d2 ≠ d0 := by decide
        have h21 : d2 ≠ d1 := by decide
        simp [out3, h10, h20, h21]
      right_inv := fun z => by
        funext d
        rcases die3_cases d with rfl | rfl | rfl
        · simp [out3]
        · have : d1 ≠ d0 := by decide
          simp [out3, this]
        · have h20 : d2 ≠ d0 := by decide
          have h21 : d2 ≠ d1 := by decide
          simp [out3, h20, h21] }
  rw [← Equiv.sum_comp e F]
  simp_rw [Fintype.sum_prod_type]
  rfl

private lemma mass3_out3 (p : Die 3 → I) (b0 b1 b2 : Bool) :
    mass p (out3 b0 b1 b2) =
      prob (p d0) b0 * prob (p d1) b1 * prob (p d2) b2 := by
  have h10 : d1 ≠ d0 := by decide
  have h20 : d2 ≠ d0 := by decide
  have h21 : d2 ≠ d1 := by decide
  have hu : (Finset.univ : Finset (Die 3)) = {d0, d1, d2} := by
    ext d; simp [die3_cases d]
  rw [mass_at, hu, Finset.prod_insert (by simp [h10.symm, h20.symm]),
    Finset.prod_pair h21.symm]
  simp [out3, h10, h20, h21, mul_assoc]

/-- Exact Pareto domination for every admissible 3-player binary profile. -/
theorem tri_pareto (p : Die 3 → I) (t : Table 3) (ht : Admissible t) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1,
      (headPoly p t ≤ r ^ 3 ∧ tailPoly p t ≤ (1 - r) ^ 2 * (1 + 2 * r)) ∨
      (headPoly p t ≤ (1 - r) ^ 2 * (1 + 2 * r) ∧ tailPoly p t ≤ r ^ 3) := by
  have h10 : d1 ≠ d0 := by decide
  have h20 : d2 ≠ d0 := by decide
  have h21 : d2 ≠ d1 := by decide
  have hd0_0 : (0 : Fin 3) ∉ d0.val := by decide
  have hd1_1 : (1 : Fin 3) ∉ d1.val := by decide
  have hd2_2 : (2 : Fin 3) ∉ d2.val := by decide
  let x0 : ℝ := (p d0 : ℝ)
  let x1 : ℝ := (p d1 : ℝ)
  let x2 : ℝ := (p d2 : ℝ)
  have hx0 : (p d0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := (p d0).property
  have hx1 : (p d1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := (p d1).property
  have hx2 : (p d2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := (p d2).property
  let g0 : Bool → Bool → Bool := fun a b => decide ((t 0 fun e => out3 false a b e.val : ℝ) = 1)
  let g1 : Bool → Bool → Bool := fun a b => decide ((t 1 fun e => out3 a false b e.val : ℝ) = 1)
  let g2 : Bool → Bool → Bool := fun a b => decide ((t 2 fun e => out3 a b false e.val : ℝ) = 1)
  have eval_t0 (b0 b1 b2 : Bool) : (t 0 fun e => out3 b0 b1 b2 e.val : ℝ) = if g0 b1 b2 then 1 else 0 := by
    have heq : (fun e : SeenDie 3 0 => out3 b0 b1 b2 e.val) =
        (fun e : SeenDie 3 0 => out3 false b1 b2 e.val) := by
      funext e
      have hne : e.val ≠ d0 := fun h => hd0_0 (h ▸ e.property)
      simp [out3, hne]
    rw [heq]
    rcases ht.2 0 (fun e => out3 false b1 b2 e.val) with h0 | h1
    · simp [g0, h0]
    · simp [g0, h1]
  have eval_t1 (b0 b1 b2 : Bool) : (t 1 fun e => out3 b0 b1 b2 e.val : ℝ) = if g1 b0 b2 then 1 else 0 := by
    have heq : (fun e : SeenDie 3 1 => out3 b0 b1 b2 e.val) =
        (fun e : SeenDie 3 1 => out3 b0 false b2 e.val) := by
      funext e
      have hne : e.val ≠ d1 := fun h => hd1_1 (h ▸ e.property)
      simp [out3, hne]
    rw [heq]
    rcases ht.2 1 (fun e => out3 b0 false b2 e.val) with h0 | h1
    · simp [g1, h0]
    · simp [g1, h1]
  have eval_t2 (b0 b1 b2 : Bool) : (t 2 fun e => out3 b0 b1 b2 e.val : ℝ) = if g2 b0 b1 then 1 else 0 := by
    have heq : (fun e : SeenDie 3 2 => out3 b0 b1 b2 e.val) =
        (fun e : SeenDie 3 2 => out3 b0 b1 false e.val) := by
      funext e
      have hne : e.val ≠ d2 := fun h => hd2_2 (h ▸ e.property)
      rcases die3_cases e.val with h | h | h
      · simp [out3, h]
      · simp [out3, h, h10]
      · exact (hne h).elim
    rw [heq]
    rcases ht.2 2 (fun e => out3 b0 b1 false e.val) with h0 | h1
    · simp [g2, h0]
    · simp [g2, h1]
  have hmono_aux (i : Fin 3) (z z' : Outcome 3)
      (hzz : ∀ e : Die 3, z e = true → z' e = true)
      (h1 : (t i fun e => z e.val : ℝ) = 1) : (t i fun e => z' e.val : ℝ) = 1 := by
    have hm := ht.1 i
    have hle : (t i fun e => z e.val : ℝ) ≤ (t i fun e => z' e.val : ℝ) :=
      hm (fun e => by cases h : z e.val; exact Bool.false_le _; rw [hzz e.val h])
    have hle' : (1 : ℝ) ≤ (t i fun e => z' e.val : ℝ) := h1 ▸ hle
    exact le_antisymm (t i fun e => z' e.val).property.2 hle'
  have hm0 : ∀ a a' b b' : Bool, (a = true → a' = true) → (b = true → b' = true) →
      g0 a b = true → g0 a' b' = true := by
    intro a a' b b' ha hb hg
    simp only [g0, decide_eq_true_eq] at hg ⊢
    apply hmono_aux 0 (out3 false a b) (out3 false a' b') _ hg
    intro e he
    rcases die3_cases e with rfl | rfl | rfl
    · simp [out3] at he
    · simp [out3, h10] at he ⊢; exact ha he
    · simp [out3, h20, h21] at he ⊢; exact hb he
  have hm1 : ∀ a a' b b' : Bool, (a = true → a' = true) → (b = true → b' = true) →
      g1 a b = true → g1 a' b' = true := by
    intro a a' b b' ha hb hg
    simp only [g1, decide_eq_true_eq] at hg ⊢
    apply hmono_aux 1 (out3 a false b) (out3 a' false b') _ hg
    intro e he
    rcases die3_cases e with rfl | rfl | rfl
    · simp [out3] at he ⊢; exact ha he
    · simp [out3, h10] at he
    · simp [out3, h20, h21] at he ⊢; exact hb he
  have hm2 : ∀ a a' b b' : Bool, (a = true → a' = true) → (b = true → b' = true) →
      g2 a b = true → g2 a' b' = true := by
    intro a a' b b' ha hb hg
    simp only [g2, decide_eq_true_eq] at hg ⊢
    apply hmono_aux 2 (out3 a b false) (out3 a' b' false) _ hg
    intro e he
    rcases die3_cases e with rfl | rfl | rfl
    · simp [out3] at he ⊢; exact ha he
    · simp [out3, h10] at he ⊢; exact hb he
    · simp [out3, h20, h21] at he
  have hH_eq : headPoly p t =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        prob (p d0) b0 * prob (p d1) b1 * prob (p d2) b2 *
        ((if g0 b1 b2 then (1 : ℝ) else 0) * (if g1 b0 b2 then 1 else 0) *
          (if g2 b0 b1 then 1 else 0)) := by
    unfold headPoly
    rw [sum_outcome3]
    apply Finset.sum_congr rfl; intro b0 _
    apply Finset.sum_congr rfl; intro b1 _
    apply Finset.sum_congr rfl; intro b2 _
    rw [mass3_out3, Fin.prod_univ_three, eval_t0, eval_t1, eval_t2]
  have hT_eq : tailPoly p t =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        prob (p d0) b0 * prob (p d1) b1 * prob (p d2) b2 *
        ((1 - if g0 b1 b2 then (1 : ℝ) else 0) * (1 - if g1 b0 b2 then 1 else 0) *
          (1 - if g2 b0 b1 then 1 else 0)) := by
    unfold tailPoly
    rw [sum_outcome3]
    apply Finset.sum_congr rfl; intro b0 _
    apply Finset.sum_congr rfl; intro b1 _
    apply Finset.sum_congr rfl; intro b2 _
    rw [mass3_out3, Fin.prod_univ_three, eval_t0, eval_t1, eval_t2]
  have hH0 : 0 ≤ headPoly p t :=
    Finset.sum_nonneg fun z _ => mul_nonneg (mass_good p z)
      (Finset.prod_nonneg fun i _ => (t i _).property.1)
  have hH1 : headPoly p t ≤ 1 := by
    calc
      headPoly p t ≤ ∑ z : Outcome 3, mass p z * 1 :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
          (Finset.prod_le_one (fun i _ => (t i _).property.1) (fun i _ => (t i _).property.2))
          (mass_good p z)
      _ = 1 := by simpa [avg] using avg_one p
  have hT0 : 0 ≤ tailPoly p t :=
    Finset.sum_nonneg fun z _ => mul_nonneg (mass_good p z)
      (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (t i _).property.2)
  have hT1 : tailPoly p t ≤ 1 := by
    calc
      tailPoly p t ≤ ∑ z : Outcome 3, mass p z * 1 :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
          (Finset.prod_le_one (fun i _ => sub_nonneg.mpr (t i _).property.2)
            (fun i _ => sub_le_self _ (t i _).property.1)) (mass_good p z)
      _ = 1 := by simpa [avg] using avg_one p
  have h_pair_prob (hH : ∃ y w, y ∈ Set.Icc (0 : ℝ) 1 ∧ w ∈ Set.Icc (0 : ℝ) 1 ∧
      headPoly p t ≤ y * w ∧ tailPoly p t ≤ (1 - y) * (1 - w)) :
      ∃ r ∈ Set.Icc (0 : ℝ) 1,
        (headPoly p t ≤ r ^ 3 ∧ tailPoly p t ≤ (1 - r) ^ 2 * (1 + 2 * r)) ∨
        (headPoly p t ≤ (1 - r) ^ 2 * (1 + 2 * r) ∧ tailPoly p t ≤ r ^ 3) := by
    obtain ⟨y, w, hy, hw, h1, h2⟩ := hH
    obtain ⟨r, hr, r1, r2⟩ := pair_prod_le_tri hy hw
    exact ⟨r, hr, .inl ⟨h1.trans r1, h2.trans r2⟩⟩
  have h_pair_swap (hH : ∃ y w, y ∈ Set.Icc (0 : ℝ) 1 ∧ w ∈ Set.Icc (0 : ℝ) 1 ∧
      tailPoly p t ≤ y * w ∧ headPoly p t ≤ (1 - y) * (1 - w)) :
      ∃ r ∈ Set.Icc (0 : ℝ) 1,
        (headPoly p t ≤ r ^ 3 ∧ tailPoly p t ≤ (1 - r) ^ 2 * (1 + 2 * r)) ∨
        (headPoly p t ≤ (1 - r) ^ 2 * (1 + 2 * r) ∧ tailPoly p t ≤ r ^ 3) := by
    obtain ⟨y, w, hy, hw, h1, h2⟩ := hH
    obtain ⟨r, hr, r1, r2⟩ := pair_prod_le_tri hy hw
    exact ⟨r, hr, .inr ⟨h2.trans r2, h1.trans r1⟩⟩
  have hite_nn (q : Bool) : 0 ≤ (if q then (1 : ℝ) else 0) := by split <;> norm_num
  have hite_le (q : Bool) : (if q then (1 : ℝ) else 0) ≤ 1 := by split <;> norm_num
  -- Helper for any case where a player outputs a single die: player i and player j share no die.
  have h_single_avg (g : Bool → Bool → Bool) (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
      (hb : b ∈ Set.Icc (0 : ℝ) 1) :
      let w := a * b * (if g true true then (1 : ℝ) else 0) +
        a * (1 - b) * (if g true false then 1 else 0) +
        (1 - a) * b * (if g false true then 1 else 0) +
        (1 - a) * (1 - b) * (if g false false then 1 else 0)
      w ∈ Set.Icc (0 : ℝ) 1 ∧
      a * b * (1 - if g true true then (1 : ℝ) else 0) +
        a * (1 - b) * (1 - if g true false then 1 else 0) +
        (1 - a) * b * (1 - if g false true then 1 else 0) +
        (1 - a) * (1 - b) * (1 - if g false false then 1 else 0) = 1 - w := by
    dsimp only
    constructor
    · constructor
      · exact add_nonneg
          (add_nonneg
            (add_nonneg (mul_nonneg (mul_nonneg ha.1 hb.1) (hite_nn _))
              (mul_nonneg (mul_nonneg ha.1 (sub_nonneg.mpr hb.2)) (hite_nn _)))
            (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) hb.1) (hite_nn _)))
          (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)) (hite_nn _))
      · have hm1 : a * b * (if g true true then (1 : ℝ) else 0) ≤ a * b :=
          mul_le_of_le_one_right (mul_nonneg ha.1 hb.1) (hite_le _)
        have hm2 : a * (1 - b) * (if g true false then (1 : ℝ) else 0) ≤ a * (1 - b) :=
          mul_le_of_le_one_right (mul_nonneg ha.1 (sub_nonneg.mpr hb.2)) (hite_le _)
        have hm3 : (1 - a) * b * (if g false true then (1 : ℝ) else 0) ≤ (1 - a) * b :=
          mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr ha.2) hb.1) (hite_le _)
        have hm4 : (1 - a) * (1 - b) * (if g false false then (1 : ℝ) else 0) ≤ (1 - a) * (1 - b) :=
          mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)) (hite_le _)
        linarith only [hm1, hm2, hm3, hm4]
    · ring
  have hterm_le (b0 b1 b2 : Bool) (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) :
      prob (p d0) b0 * prob (p d1) b1 * prob (p d2) b2 * u ≤
      prob (p d0) b0 * prob (p d1) b1 * prob (p d2) b2 * v :=
    mul_le_mul_of_nonneg_left huv
      (mul_nonneg (mul_nonneg (prob_nonneg _ _) (prob_nonneg _ _)) (prob_nonneg _ _))
  have hprod_le (q0 q1 q2 : Bool) :
      (if q0 then (1 : ℝ) else 0) * (if q1 then 1 else 0) * (if q2 then 1 else 0) ≤
      (if q0 then (1 : ℝ) else 0) * (if q1 then 1 else 0) :=
    mul_le_of_le_one_right (mul_nonneg (hite_nn _) (hite_nn _)) (hite_le _)
  have hdrop2H : headPoly p t ≤
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        prob (p d0) b0 * prob (p d1) b1 * prob (p d2) b2 *
        ((if g0 b1 b2 then (1 : ℝ) else 0) * (if g1 b0 b2 then 1 else 0)) := by
    rw [hH_eq]
    exact Finset.sum_le_sum fun b0 _ => Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun b2 _ =>
      hterm_le b0 b1 b2 _ _ (mul_nonneg (mul_nonneg (hite_nn _) (hite_nn _)) (hite_nn _)) (hprod_le _ _ _)
  have hdrop2T : tailPoly p t ≤
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        prob (p d0) b0 * prob (p d1) b1 * prob (p d2) b2 *
        ((1 - if g0 b1 b2 then (1 : ℝ) else 0) * (1 - if g1 b0 b2 then 1 else 0)) := by
    rw [hT_eq]
    exact Finset.sum_le_sum fun b0 _ => Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun b2 _ =>
      hterm_le b0 b1 b2 _ _
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hite_le _)) (sub_nonneg.mpr (hite_le _)))
          (sub_nonneg.mpr (hite_le _)))
        (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr (hite_le _)) (sub_nonneg.mpr (hite_le _)))
          (sub_le_self _ (hite_nn _)))
  have hdrop1H : headPoly p t ≤
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        prob (p d0) b0 * prob (p d1) b1 * prob (p d2) b2 *
        ((if g0 b1 b2 then (1 : ℝ) else 0) * (if g2 b0 b1 then 1 else 0)) := by
    rw [hH_eq]
    exact Finset.sum_le_sum fun b0 _ => Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun b2 _ =>
      hterm_le b0 b1 b2 _ _ (mul_nonneg (mul_nonneg (hite_nn _) (hite_nn _)) (hite_nn _))
        (by
          have := mul_le_of_le_one_right
            (mul_nonneg (hite_nn (g0 b1 b2)) (hite_nn (g2 b0 b1))) (hite_le (g1 b0 b2))
          linarith only [this])
  have hdrop1T : tailPoly p t ≤
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        prob (p d0) b0 * prob (p d1) b1 * prob (p d2) b2 *
        ((1 - if g0 b1 b2 then (1 : ℝ) else 0) * (1 - if g2 b0 b1 then 1 else 0)) := by
    rw [hT_eq]
    exact Finset.sum_le_sum fun b0 _ => Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun b2 _ =>
      hterm_le b0 b1 b2 _ _
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hite_le _)) (sub_nonneg.mpr (hite_le _)))
          (sub_nonneg.mpr (hite_le _)))
        (by
          have := mul_le_of_le_one_right
            (mul_nonneg (sub_nonneg.mpr (hite_le (g0 b1 b2))) (sub_nonneg.mpr (hite_le (g2 b0 b1))))
            (sub_le_self _ (hite_nn (g1 b0 b2)))
          linarith only [this])
  have hdrop0H : headPoly p t ≤
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        prob (p d0) b0 * prob (p d1) b1 * prob (p d2) b2 *
        ((if g1 b0 b2 then (1 : ℝ) else 0) * (if g2 b0 b1 then 1 else 0)) := by
    rw [hH_eq]
    exact Finset.sum_le_sum fun b0 _ => Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun b2 _ =>
      hterm_le b0 b1 b2 _ _ (mul_nonneg (mul_nonneg (hite_nn _) (hite_nn _)) (hite_nn _))
        (by
          have := mul_le_of_le_one_right
            (mul_nonneg (hite_nn (g1 b0 b2)) (hite_nn (g2 b0 b1))) (hite_le (g0 b1 b2))
          linarith only [this])
  have hdrop0T : tailPoly p t ≤
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        prob (p d0) b0 * prob (p d1) b1 * prob (p d2) b2 *
        ((1 - if g1 b0 b2 then (1 : ℝ) else 0) * (1 - if g2 b0 b1 then 1 else 0)) := by
    rw [hT_eq]
    exact Finset.sum_le_sum fun b0 _ => Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun b2 _ =>
      hterm_le b0 b1 b2 _ _
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hite_le _)) (sub_nonneg.mpr (hite_le _)))
          (sub_nonneg.mpr (hite_le _)))
        (by
          have := mul_le_of_le_one_right
            (mul_nonneg (sub_nonneg.mpr (hite_le (g1 b0 b2))) (sub_nonneg.mpr (hite_le (g2 b0 b1))))
            (sub_le_self _ (hite_nn (g0 b1 b2)))
          linarith only [this])
  -- Split all 6 monotone cases for g0, g1, g2.
  rcases mono_bool2_cases g0 hm0 with c0 | c0 | c0 | c0 | c0 | c0
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, .inl ⟨?_, by linarith only [hT1]⟩⟩
    rw [hH_eq]; simp [c0]
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, .inl ⟨by linarith only [hH1], ?_⟩⟩
    rw [hT_eq]; simp [c0]
  · -- g0 b1 b2 = b1 (reads d1 only), independent from g1 (reads d0, d2).
    obtain ⟨hw, hcw⟩ := h_single_avg g1 x0 x2 hx0 hx2
    apply h_pair_prob
    refine ⟨x1, _, hx1, hw, ?_, ?_⟩
    · refine hdrop2H.trans_eq ?_
      simp only [c0, Fintype.sum_bool, prob, x0, x1, x2, Bool.false_eq_true, ↓reduceIte]
      ring
    · rw [← hcw]
      refine hdrop2T.trans_eq ?_
      simp only [c0, Fintype.sum_bool, prob, x0, x1, x2, Bool.false_eq_true, ↓reduceIte]
      ring
  · -- g0 b1 b2 = b2 (reads d2 only), independent from g2 (reads d0, d1).
    obtain ⟨hw, hcw⟩ := h_single_avg g2 x0 x1 hx0 hx1
    apply h_pair_prob
    refine ⟨x2, _, hx2, hw, ?_, ?_⟩
    · refine hdrop1H.trans_eq ?_
      simp only [c0, Fintype.sum_bool, prob, x0, x1, x2, Bool.false_eq_true, ↓reduceIte]
      ring
    · rw [← hcw]
      refine hdrop1T.trans_eq ?_
      simp only [c0, Fintype.sum_bool, prob, x0, x1, x2, Bool.false_eq_true, ↓reduceIte]
      ring
  · -- g0 = and
    rcases mono_bool2_cases g1 hm1 with c1 | c1 | c1 | c1 | c1 | c1
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, .inl ⟨?_, by linarith only [hT1]⟩⟩
      rw [hH_eq]; simp [c1]
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, .inl ⟨by linarith only [hH1], ?_⟩⟩
      rw [hT_eq]; simp [c1]
    · -- g1 = fst (d0), independent from g0 (d1, d2).
      obtain ⟨hw, hcw⟩ := h_single_avg g0 x1 x2 hx1 hx2
      apply h_pair_prob
      refine ⟨x0, _, hx0, hw, ?_, ?_⟩
      · refine hdrop2H.trans_eq ?_
        simp only [c0, c1, Fintype.sum_bool, prob, x0, x1, x2, Bool.false_eq_true, ↓reduceIte]
        ring
      · rw [← hcw]
        refine hdrop2T.trans_eq ?_
        simp only [c0, c1, Fintype.sum_bool, prob, x0, x1, x2, Bool.false_eq_true, ↓reduceIte]
        ring
    · -- g1 = snd (d2), independent from g2 (d0, d1).
      obtain ⟨hw, hcw⟩ := h_single_avg g2 x0 x1 hx0 hx1
      apply h_pair_prob
      refine ⟨x2, _, hx2, hw, ?_, ?_⟩
      · refine hdrop0H.trans_eq ?_
        simp only [c0, c1, Fintype.sum_bool, prob, x0, x1, x2, Bool.false_eq_true, ↓reduceIte]
        ring
      · rw [← hcw]
        refine hdrop0T.trans_eq ?_
        simp only [c0, c1, Fintype.sum_bool, prob, x0, x1, x2, Bool.false_eq_true, ↓reduceIte]
        ring
    · -- g0 = and, g1 = and
      rcases mono_bool2_cases g2 hm2 with c2 | c2 | c2 | c2 | c2 | c2
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, .inl ⟨?_, by linarith only [hT1]⟩⟩
        rw [hH_eq]; simp [c2]
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, .inl ⟨by linarith only [hH1], ?_⟩⟩
        rw [hT_eq]; simp [c2]
      · -- g2 = fst (d0), independent from g0 (d1, d2)
        apply h_pair_prob
        refine ⟨x0, x1 * x2, hx0, ⟨mul_nonneg hx1.1 hx2.1, mul_le_one₀ hx1.2 hx2.1 hx2.2⟩, ?_, ?_⟩
        · rw [hH_eq]; simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; linarith only []
        · rw [hT_eq]; simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; linarith only []
      · -- g2 = snd (d1), independent from g1 (d0, d2)
        apply h_pair_prob
        refine ⟨x1, x0 * x2, hx1, ⟨mul_nonneg hx0.1 hx2.1, mul_le_one₀ hx0.2 hx2.1 hx2.2⟩, ?_, ?_⟩
        · rw [hH_eq]; simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; linarith only []
        · rw [hT_eq]; simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; linarith only []
      · -- (and, and, and)
        obtain ⟨r, hr, r1, r2⟩ := and3_le_tri hx0 hx1 hx2
        refine ⟨r, hr, .inl ⟨?_, ?_⟩⟩
        · rw [hH_eq]; simp only [c0, c1, c2, Fintype.sum_bool, prob, Bool.false_eq_true, ↓reduceIte,
            Bool.and_self, Bool.and_false, Bool.false_and, mul_one, mul_zero, zero_mul, add_zero, zero_add]
          linarith only [r1]
        · rw [hT_eq]; simp only [c0, c1, c2, Fintype.sum_bool, prob, Bool.false_eq_true, ↓reduceIte,
            Bool.and_self, Bool.and_false, Bool.false_and, sub_self, sub_zero,
            mul_one, mul_zero, zero_mul, add_zero, zero_add]
          have heq :
              x0 * (1 - x1) * (1 - x2) + (1 - x0) * x1 * (1 - x2) +
              (1 - x0) * (1 - x1) * x2 + (1 - x0) * (1 - x1) * (1 - x2) =
              1 - x0 * x1 - x0 * x2 - x1 * x2 + 2 * x0 * x1 * x2 := by ring
          nlinarith only [r2, heq]
      · -- (and, and, or): H = x0*x1*x2 ≤ x0*x1, T = (1-x0)*(1-x1)
        apply h_pair_prob
        refine ⟨x0, x1, hx0, hx1, ?_, ?_⟩
        · rw [hH_eq]; simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]
          exact mul_le_of_le_one_right (mul_nonneg hx0.1 hx1.1) hx2.2
        · rw [hT_eq]; simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]
          nlinarith only [hx0.2, hx1.2, hx2.1, hx2.2]
    · -- g0 = and, g1 = or
      rcases mono_bool2_cases g2 hm2 with c2 | c2 | c2 | c2 | c2 | c2
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, .inl ⟨?_, by linarith only [hT1]⟩⟩
        rw [hH_eq]; simp [c2]
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, .inl ⟨by linarith only [hH1], ?_⟩⟩
        rw [hT_eq]; simp [c2]
      · apply h_pair_prob
        refine ⟨x0, x1 * x2, hx0, ⟨mul_nonneg hx1.1 hx2.1, mul_le_one₀ hx1.2 hx2.1 hx2.2⟩, ?_, ?_⟩
        · refine hdrop1H.trans_eq ?_
          simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; ring
        · refine hdrop1T.trans_eq ?_
          simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; ring
      · apply h_pair_swap
        refine ⟨1 - x1, (1 - x0) * (1 - x2), ⟨sub_nonneg.mpr hx1.2, sub_le_self _ hx1.1⟩,
          ⟨mul_nonneg (sub_nonneg.mpr hx0.2) (sub_nonneg.mpr hx2.2),
           mul_le_one₀ (sub_le_self _ hx0.1) (sub_nonneg.mpr hx2.2) (sub_le_self _ hx2.1)⟩, ?_, ?_⟩
        · refine hdrop0T.trans_eq ?_
          simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; ring
        · refine hdrop0H.trans_eq ?_
          simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; ring
      · -- (and, or, and): H = x0*x1*x2 ≤ x0*x2, T = (1-x0)*(1-x2)
        apply h_pair_prob
        refine ⟨x0, x2, hx0, hx2, ?_, ?_⟩
        · rw [hH_eq]; simp [c0, c1, c2, prob, x0, x2]
          calc
            (p d0 : ℝ) * (p d1 : ℝ) * (p d2 : ℝ) = ((p d0 : ℝ) * (p d2 : ℝ)) * (p d1 : ℝ) := by ring
            _ ≤ (p d0 : ℝ) * (p d2 : ℝ) := mul_le_of_le_one_right (mul_nonneg hx0.1 hx2.1) hx1.2
        · rw [hT_eq]; simp [c0, c1, c2, prob, x0, x2]; linarith only []
      · -- (and, or, or): swap! T = (1-x0)*(1-x1)*(1-x2) ≤ (1-x1)*(1-x2), H = x1*x2
        apply h_pair_swap
        refine ⟨1 - x1, 1 - x2, ⟨sub_nonneg.mpr hx1.2, sub_le_self _ hx1.1⟩,
          ⟨sub_nonneg.mpr hx2.2, sub_le_self _ hx2.1⟩, ?_, ?_⟩
        · rw [hT_eq]; simp [c0, c1, c2, prob, x1, x2]
          calc
            (1 - (p d0 : ℝ)) * (1 - (p d1 : ℝ)) * (1 - (p d2 : ℝ))
              = (1 - (p d0 : ℝ)) * ((1 - (p d1 : ℝ)) * (1 - (p d2 : ℝ))) := by ring
            _ ≤ (1 - (p d1 : ℝ)) * (1 - (p d2 : ℝ)) :=
              mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr hx1.2) (sub_nonneg.mpr hx2.2)) (sub_le_self _ hx0.1)
        · rw [hH_eq]; simp [c0, c1, c2, prob, x1, x2]; linarith only []
  · -- g0 = or
    rcases mono_bool2_cases g1 hm1 with c1 | c1 | c1 | c1 | c1 | c1
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, .inl ⟨?_, by linarith only [hT1]⟩⟩
      rw [hH_eq]; simp [c1]
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, .inl ⟨by linarith only [hH1], ?_⟩⟩
      rw [hT_eq]; simp [c1]
    · obtain ⟨hw, hcw⟩ := h_single_avg g0 x1 x2 hx1 hx2
      apply h_pair_prob
      refine ⟨x0, _, hx0, hw, ?_, ?_⟩
      · refine hdrop2H.trans_eq ?_
        simp only [c0, c1, Fintype.sum_bool, prob, x0, x1, x2, Bool.false_eq_true, ↓reduceIte]; ring
      · rw [← hcw]
        refine hdrop2T.trans_eq ?_
        simp only [c0, c1, Fintype.sum_bool, prob, x0, x1, x2, Bool.false_eq_true, ↓reduceIte]; ring
    · obtain ⟨hw, hcw⟩ := h_single_avg g2 x0 x1 hx0 hx1
      apply h_pair_prob
      refine ⟨x2, _, hx2, hw, ?_, ?_⟩
      · refine hdrop0H.trans_eq ?_
        simp only [c0, c1, Fintype.sum_bool, prob, x0, x1, x2, Bool.false_eq_true, ↓reduceIte]; ring
      · rw [← hcw]
        refine hdrop0T.trans_eq ?_
        simp only [c0, c1, Fintype.sum_bool, prob, x0, x1, x2, Bool.false_eq_true, ↓reduceIte]; ring
    · -- g0 = or, g1 = and
      rcases mono_bool2_cases g2 hm2 with c2 | c2 | c2 | c2 | c2 | c2
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, .inl ⟨?_, by linarith only [hT1]⟩⟩
        rw [hH_eq]; simp [c2]
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, .inl ⟨by linarith only [hH1], ?_⟩⟩
        rw [hT_eq]; simp [c2]
      · apply h_pair_swap
        refine ⟨1 - x0, (1 - x1) * (1 - x2), ⟨sub_nonneg.mpr hx0.2, sub_le_self _ hx0.1⟩,
          ⟨mul_nonneg (sub_nonneg.mpr hx1.2) (sub_nonneg.mpr hx2.2),
           mul_le_one₀ (sub_le_self _ hx1.1) (sub_nonneg.mpr hx2.2) (sub_le_self _ hx2.1)⟩, ?_, ?_⟩
        · refine hdrop1T.trans_eq ?_
          simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; ring
        · refine hdrop1H.trans_eq ?_
          simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; ring
      · apply h_pair_prob
        refine ⟨x1, x0 * x2, hx1, ⟨mul_nonneg hx0.1 hx2.1, mul_le_one₀ hx0.2 hx2.1 hx2.2⟩, ?_, ?_⟩
        · refine hdrop0H.trans_eq ?_
          simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; ring
        · refine hdrop0T.trans_eq ?_
          simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; ring
      · -- (or, and, and): H = x0*x1*x2 ≤ x1*x2, T = (1-x1)*(1-x2)
        apply h_pair_prob
        refine ⟨x1, x2, hx1, hx2, ?_, ?_⟩
        · rw [hH_eq]; simp [c0, c1, c2, prob, x1, x2]
          calc
            (p d0 : ℝ) * (p d1 : ℝ) * (p d2 : ℝ) = (p d0 : ℝ) * ((p d1 : ℝ) * (p d2 : ℝ)) := by ring
            _ ≤ (p d1 : ℝ) * (p d2 : ℝ) := mul_le_of_le_one_left (mul_nonneg hx1.1 hx2.1) hx0.2
        · rw [hT_eq]; simp [c0, c1, c2, prob, x1, x2]; linarith only []
      · -- (or, and, or): swap! T = (1-x0)*(1-x1)*(1-x2) ≤ (1-x0)*(1-x2), H = x0*x2
        apply h_pair_swap
        refine ⟨1 - x0, 1 - x2, ⟨sub_nonneg.mpr hx0.2, sub_le_self _ hx0.1⟩,
          ⟨sub_nonneg.mpr hx2.2, sub_le_self _ hx2.1⟩, ?_, ?_⟩
        · rw [hT_eq]; simp [c0, c1, c2, prob, x0, x2]
          calc
            (1 - (p d0 : ℝ)) * (1 - (p d1 : ℝ)) * (1 - (p d2 : ℝ))
              = ((1 - (p d0 : ℝ)) * (1 - (p d2 : ℝ))) * (1 - (p d1 : ℝ)) := by ring
            _ ≤ (1 - (p d0 : ℝ)) * (1 - (p d2 : ℝ)) :=
              mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hx0.2) (sub_nonneg.mpr hx2.2)) (sub_le_self _ hx1.1)
        · rw [hH_eq]; simp [c0, c1, c2, prob, x0, x2]; linarith only []
    · -- g0 = or, g1 = or
      rcases mono_bool2_cases g2 hm2 with c2 | c2 | c2 | c2 | c2 | c2
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, .inl ⟨?_, by linarith only [hT1]⟩⟩
        rw [hH_eq]; simp [c2]
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, .inl ⟨by linarith only [hH1], ?_⟩⟩
        rw [hT_eq]; simp [c2]
      · apply h_pair_swap
        refine ⟨1 - x0, (1 - x1) * (1 - x2), ⟨sub_nonneg.mpr hx0.2, sub_le_self _ hx0.1⟩,
          ⟨mul_nonneg (sub_nonneg.mpr hx1.2) (sub_nonneg.mpr hx2.2),
           mul_le_one₀ (sub_le_self _ hx1.1) (sub_nonneg.mpr hx2.2) (sub_le_self _ hx2.1)⟩, ?_, ?_⟩
        · rw [hT_eq]; simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; linarith only []
        · rw [hH_eq]; simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; linarith only []
      · apply h_pair_swap
        refine ⟨1 - x1, (1 - x0) * (1 - x2), ⟨sub_nonneg.mpr hx1.2, sub_le_self _ hx1.1⟩,
          ⟨mul_nonneg (sub_nonneg.mpr hx0.2) (sub_nonneg.mpr hx2.2),
           mul_le_one₀ (sub_le_self _ hx0.1) (sub_nonneg.mpr hx2.2) (sub_le_self _ hx2.1)⟩, ?_, ?_⟩
        · rw [hT_eq]; simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; linarith only []
        · rw [hH_eq]; simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; linarith only []
      · -- (or, or, and): swap! T = (1-x0)*(1-x1)*(1-x2) ≤ (1-x0)*(1-x1), H = x0*x1
        apply h_pair_swap
        refine ⟨1 - x0, 1 - x1, ⟨sub_nonneg.mpr hx0.2, sub_le_self _ hx0.1⟩,
          ⟨sub_nonneg.mpr hx1.2, sub_le_self _ hx1.1⟩, ?_, ?_⟩
        · rw [hT_eq]; simp [c0, c1, c2, prob, x0, x1]
          exact mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hx0.2) (sub_nonneg.mpr hx1.2)) (sub_le_self _ hx2.1)
        · rw [hH_eq]; simp [c0, c1, c2, prob, x0, x1]; linarith only []
      · -- (or, or, or)
        let y0 := 1 - x0; let y1 := 1 - x1; let y2 := 1 - x2
        have hy0 : y0 ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx0.2, sub_le_self _ hx0.1⟩
        have hy1 : y1 ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx1.2, sub_le_self _ hx1.1⟩
        have hy2 : y2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx2.2, sub_le_self _ hx2.1⟩
        obtain ⟨r, hr, r1, r2⟩ := and3_le_tri hy0 hy1 hy2
        refine ⟨r, hr, .inr ⟨?_, ?_⟩⟩
        · rw [hH_eq]; simp only [c0, c1, c2, Fintype.sum_bool, prob, Bool.false_eq_true, ↓reduceIte,
            Bool.or_self, Bool.or_true, Bool.true_or, mul_one, mul_zero, zero_mul, add_zero, zero_add]
          have heq :
              x0 * x1 * x2 + x0 * x1 * (1 - x2) + x0 * (1 - x1) * x2 + (1 - x0) * x1 * x2 =
              1 - y0 * y1 - y0 * y2 - y1 * y2 + 2 * y0 * y1 * y2 := by dsimp [y0, y1, y2]; ring
          nlinarith only [r2, heq]
        · rw [hT_eq]; simp only [c0, c1, c2, Fintype.sum_bool, prob, Bool.false_eq_true, ↓reduceIte,
            Bool.or_self, Bool.or_true, Bool.true_or, sub_self, sub_zero,
            mul_one, mul_zero, zero_mul, add_zero, zero_add]
          have heq : (1 - x0) * (1 - x1) * (1 - x2) = y0 * y1 * y2 := rfl
          linarith only [r1, heq]

/-- Any 3-player subset T (even with arbitrary private dice shared with Sᶜ)
is dominated by the group-of-three Pareto curve. -/
theorem col_tri_pareto {n : ℕ} (p : Die n → I) (t : Table n) {T : Finset (Fin n)}
    (hT : T.card = 3) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1,
      (col p t T true ≤ r ^ 3 ∧ col p t T false ≤ (1 - r) ^ 2 * (1 + 2 * r)) ∨
      (col p t T true ≤ (1 - r) ^ 2 * (1 + 2 * r) ∧ col p t T false ≤ r ^ 3) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hTeq⟩ := Finset.card_eq_three.mp hT
  let e : Fin 3 → Fin n := ![a, b, c]
  have he_inj : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [e, hab.symm, hac.symm, hbc.symm]
  let mapD : Die 3 → Die n := fun d =>
    ⟨d.val.image e, by rw [Finset.card_image_of_injective _ he_inj, d.property]⟩
  have mapD_inj : Function.Injective mapD := by
    intro d d' h
    have hv := congrArg Subtype.val h
    exact Subtype.ext (Finset.image_injective he_inj hv)
  have mapD_mem (i : Fin 3) (d : Die 3) : e i ∈ (mapD d).val ↔ i ∈ d.val := by
    simp [mapD, he_inj.eq_iff]
  let e0 : Die n := mapD d0
  let e1 : Die n := mapD d1
  let e2 : Die n := mapD d2
  have he10 : e1 ≠ e0 := fun h => by have := mapD_inj h; revert this; decide
  have he20 : e2 ≠ e0 := fun h => by have := mapD_inj h; revert this; decide
  have he21 : e2 ≠ e1 := fun h => by have := mapD_inj h; revert this; decide
  let p3 : Die 3 → I := fun d => p (mapD d)
  let patch3 (z : Outcome 3) (w : Outcome n) : Outcome n := fun d =>
    if d = e0 then z d0 else if d = e1 then z d1 else if d = e2 then z d2 else w d
  let t3 : Table 3 := fun i r =>
    let z : Outcome 3 := fun d => if h : i ∈ d.val then r ⟨d, h⟩ else false
    ⟨avg p (fun w => (t (e i) (fun d => patch3 z w d.val) : ℝ)),
      avg_nonneg (fun _ => (t (e i) _).property.1) p,
      (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (t (e i) _).property.2 (mass_good p w)).trans_eq
        (by simpa [avg] using avg_one p)⟩
  have hface_avg (i : Fin 3) (z : Outcome 3) (b : Bool) :
      avg p (fun w => face b (t (e i) (fun d => patch3 z w d.val))) =
      face b (t3 i fun d => z d.val) := by
    have hpatch_eq (w : Outcome n) :
        t (e i) (fun d => patch3 z w d.val) =
        t (e i) (fun d => patch3 (fun q => if h : i ∈ q.val then z q else false) w d.val) := by
      congr 1; funext d
      dsimp only [patch3]
      by_cases h0 : d.val = e0
      · have hi0 : i ∈ d0.val := (mapD_mem i d0).mp (show e i ∈ e0.val by rw [← h0]; exact d.property)
        simp [h0, hi0]
      by_cases h1 : d.val = e1
      · have hi1 : i ∈ d1.val := (mapD_mem i d1).mp (show e i ∈ e1.val by rw [← h1]; exact d.property)
        simp [h1, he10, hi1]
      by_cases h2 : d.val = e2
      · have hi2 : i ∈ d2.val := (mapD_mem i d2).mp (show e i ∈ e2.val by rw [← h2]; exact d.property)
        simp [h2, he20, he21, hi2]
      simp [h0, h1, h2]
    cases b
    · simp only [face, Bool.false_eq_true, ↓reduceIte, t3]
      change avg p (fun w => 1 - (t (e i) (fun d => patch3 z w d.val) : ℝ)) =
        1 - avg p (fun w => (t (e i) (fun d => patch3 (fun q => if h : i ∈ q.val then z q else false) w d.val) : ℝ))
      unfold avg
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [show ∑ w, mass p w = 1 by simpa [avg] using avg_one p]
      congr 1; apply Finset.sum_congr rfl; intro w _
      rw [hpatch_eq w]
    · simp only [face, ↓reduceIte, t3]
      change avg p (fun w => (t (e i) (fun d => patch3 z w d.val) : ℝ)) =
        avg p (fun w => (t (e i) (fun d => patch3 (fun q => if h : i ∈ q.val then z q else false) w d.val) : ℝ))
      unfold avg
      apply Finset.sum_congr rfl; intro w _
      dsimp only; rw [hpatch_eq w]
  -- Helper: pinning a die d preserves avg of any function ignoring d.
  have pin_ign {g : Outcome n → ℝ} {d : Die n}
      (hg : ∀ x y, (∀ q ≠ d, x q = y q) → g x = g y) (q : Die n → I) (s : Bool) :
      avg (pin q d s) g = avg q g := by
    unfold avg
    rw [← finite_integral _ g, ← finite_integral _ g]
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall fun u => hg _ _ fun x hx => ?_
    simp only [bits, pin, Function.update_of_ne hx]
  -- Helper: for any fixed z : Outcome 3, the 3 patched factors are mutually independent under p.
  have patch3_indep (z : Outcome 3) (bl : Bool) :
      avg p (fun w => ∏ i : Fin 3, face bl (t (e i) (fun d => patch3 z w d.val))) =
      ∏ i : Fin 3, avg p (fun w => face bl (t (e i) (fun d => patch3 z w d.val))) := by
    have hread (i : Fin 3) (w u : Outcome n)
        (hwu : ∀ d : Die n, e i ∈ d.val → d ≠ e0 → d ≠ e1 → d ≠ e2 → w d = u d) :
        face bl (t (e i) (fun d => patch3 z w d.val)) =
        face bl (t (e i) (fun d => patch3 z u d.val)) := by
      congr 1; congr 1; funext d
      dsimp only [patch3]
      by_cases h0 : d.val = e0
      · simp [h0]
      by_cases h1 : d.val = e1
      · simp [h1]
      by_cases h2 : d.val = e2
      · simp [h2]
      simp [h0, h1, h2, hwu d.val d.property h0 h1 h2]
    have hrec : ∀ (k : ℕ) (q : Die n → I), (live q).card = k →
        avg q (fun w => ∏ i : Fin 3, face bl (t (e i) (fun d => patch3 z w d.val))) =
        ∏ i : Fin 3, avg q (fun w => face bl (t (e i) (fun d => patch3 z w d.val))) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro q hqk
        by_cases hl : live q = ∅
        · obtain ⟨w, hw⟩ := pure_law hl; simp only [hw]
        obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hl
        have hIH (s : Bool) := ih (live (pin q d s)).card (hqk ▸ pin_live hd s) (pin q d s) rfl
        rw [avg_split q d, hIH false, hIH true]
        by_cases htri : d = e0 ∨ d = e1 ∨ d = e2
        · have hign (i : Fin 3) (s : Bool) :
              avg (pin q d s) (fun w => face bl (t (e i) (fun x => patch3 z w x.val))) =
              avg q (fun w => face bl (t (e i) (fun x => patch3 z w x.val))) := by
            apply pin_ign
            intro x y hxy
            apply hread i x y
            intro x' _ h0 h1 h2
            exact hxy x' (by rcases htri with rfl | rfl | rfl <;> assumption)
          simp only [hign]; ring
        · push Not at htri
          by_cases hhit : ∃ i : Fin 3, e i ∈ d.val
          · obtain ⟨i₀, hi₀⟩ := hhit
            have hother (j : Fin 3) (hj : j ≠ i₀) (s : Bool) :
                avg (pin q d s) (fun w => face bl (t (e j) (fun x => patch3 z w x.val))) =
                avg q (fun w => face bl (t (e j) (fun x => patch3 z w x.val))) := by
              apply pin_ign
              intro x y hxy
              apply hread j x y
              intro x' hx' h0 h1 h2
              by_cases hx'd : x' = d
              · exfalso
                subst x'
                have hd_eq := die_pair_eq hi₀ hx' (fun h => hj (he_inj h.symm))
                let d3 : Die 3 := ⟨{i₀, j}, Finset.card_pair hj.symm⟩
                have hd_map : d = mapD d3 := Subtype.ext (by simp [mapD, d3, hd_eq])
                rcases die3_cases d3 with h | h | h
                · exact htri.1 (hd_map.trans (congrArg mapD h))
                · exact htri.2.1 (hd_map.trans (congrArg mapD h))
                · exact htri.2.2 (hd_map.trans (congrArg mapD h))
              · exact hxy x' hx'd
            have hprod (s : Bool) :
                ∏ i : Fin 3, avg (pin q d s) (fun w => face bl (t (e i) (fun x => patch3 z w x.val))) =
                avg (pin q d s) (fun w => face bl (t (e i₀) (fun x => patch3 z w x.val))) *
                ∏ j ∈ Finset.univ.erase i₀, avg q (fun w => face bl (t (e j) (fun x => patch3 z w x.val))) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
              congr 1
              exact Finset.prod_congr rfl fun j hj => hother j (Finset.mem_erase.mp hj).1 s
            rw [hprod false, hprod true,
              ← Finset.mul_prod_erase Finset.univ (fun i => avg q _) (Finset.mem_univ i₀),
              avg_split q d (fun w => face bl (t (e i₀) (fun x => patch3 z w x.val)))]
            ring
          · push Not at hhit
            have hign (i : Fin 3) (s : Bool) :
                avg (pin q d s) (fun w => face bl (t (e i) (fun x => patch3 z w x.val))) =
                avg q (fun w => face bl (t (e i) (fun x => patch3 z w x.val))) := by
              apply pin_ign
              intro x y hxy
              apply hread i x y
              intro x' hx' _ _ _
              exact hxy x' (fun h => hhit i (h ▸ hx'))
            simp only [hign]; ring
    exact hrec (live p).card p rfl
  -- Match col p t T bl with col p3 t3 univ bl by splitting p on e0, e1, e2.
  have hcol_eq (bl : Bool) :
      col p t T bl = ∑ z : Outcome 3, mass p3 z * ∏ i : Fin 3, face bl (t3 i fun d => z d.val) := by
    have heval (b0 b1 b2 : Bool) :
        avg (pin (pin (pin p e0 b0) e1 b1) e2 b2) (unanimous t T bl) =
        avg p (fun w => ∏ i : Fin 3, face bl (t (e i) (fun d => patch3 (out3 b0 b1 b2) w d.val))) := by
      have hpin_eq : avg (pin (pin (pin p e0 b0) e1 b1) e2 b2) (unanimous t T bl) =
          avg (pin (pin (pin p e0 b0) e1 b1) e2 b2)
            (fun w => ∏ i : Fin 3, face bl (t (e i) (fun d => patch3 (out3 b0 b1 b2) w d.val))) := by
        unfold avg
        apply Finset.sum_congr rfl; intro w _
        rcases (mass_good _ w).eq_or_lt with hz | hz
        · rw [← hz, zero_mul, zero_mul]
        congr 1
        have hw0 : w e0 = b0 := by
          have hh := support.mp hz e0
          simp [pin, he10.symm, he20.symm] at hh
          cases b0 <;> cases h : w e0 <;> simp [h, prob] at hh ⊢
        have hw1 : w e1 = b1 := by
          have hh := support.mp hz e1
          simp [pin, he21.symm] at hh
          cases b1 <;> cases h : w e1 <;> simp [h, prob] at hh ⊢
        have hw2 : w e2 = b2 := by
          have hh := support.mp hz e2
          simp [pin] at hh
          cases b2 <;> cases h : w e2 <;> simp [h, prob] at hh ⊢
        have hpw : patch3 (out3 b0 b1 b2) w = w := by
          funext d
          dsimp only [patch3, out3]
          by_cases h0 : d = e0
          · subst d; simp [hw0]
          by_cases h1 : d = e1
          · subst d
            have h10 : d1 ≠ d0 := by decide
            simp only [he10, h10, ↓reduceIte, hw1]
          by_cases h2 : d = e2
          · subst d
            have h20 : d2 ≠ d0 := by decide
            have h21 : d2 ≠ d1 := by decide
            simp only [he20, he21, h20, h21, ↓reduceIte, hw2]
          simp [h0, h1, h2]
        dsimp only
        rw [hpw, unanimous, hTeq, Fin.prod_univ_three,
          Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]
        simp [e, mul_assoc]
      rw [hpin_eq]
      have hign_d (d : Die n) (hd : d = e0 ∨ d = e1 ∨ d = e2) (q : Die n → I) (s : Bool) :
          avg (pin q d s) (fun w => ∏ i : Fin 3, face bl (t (e i) (fun x => patch3 (out3 b0 b1 b2) w x.val))) =
          avg q (fun w => ∏ i : Fin 3, face bl (t (e i) (fun x => patch3 (out3 b0 b1 b2) w x.val))) := by
        apply pin_ign; intro x y hxy
        apply Finset.prod_congr rfl; intro i _
        congr 1; congr 1; funext x'
        dsimp only [patch3]
        by_cases h0 : x'.val = e0
        · simp [h0]
        by_cases h1 : x'.val = e1
        · simp [h1]
        by_cases h2 : x'.val = e2
        · simp [h2]
        simp [h0, h1, h2, hxy x'.val (by rcases hd with rfl | rfl | rfl <;> assumption)]
      rw [hign_d e2 (.inr (.inr rfl)), hign_d e1 (.inr (.inl rfl)), hign_d e0 (.inl rfl)]
    rw [sum_outcome3]
    unfold col
    rw [avg_split p e0]
    rw [avg_split (pin p e0 false) e1, avg_split (pin p e0 true) e1]
    rw [avg_split (pin (pin p e0 false) e1 false) e2,
      avg_split (pin (pin p e0 false) e1 true) e2,
      avg_split (pin (pin p e0 true) e1 false) e2,
      avg_split (pin (pin p e0 true) e1 true) e2]
    simp_rw [heval, patch3_indep, hface_avg, mass3_out3]
    simp only [pin, Function.update_of_ne he10, Function.update_of_ne he20,
      Function.update_of_ne he21, Fintype.sum_bool, prob, p3, e0, e1, e2,
      Bool.false_eq_true, ↓reduceIte]
    ring
  obtain ⟨q3, u3, hu3, hH, hT⟩ :=
    Pareto.dominate (n := 3) (by decide) (bprofile p3 t3) (bprofile_meas p3 t3)
  rw [head_eq, show headPoly p3 t3 = col p t T true from (hcol_eq true).symm] at hH
  rw [tail_eq, show tailPoly p3 t3 = col p t T false from (hcol_eq false).symm] at hT
  obtain ⟨r, hr, hdom⟩ := tri_pareto q3 u3 hu3
  refine ⟨r, hr, ?_⟩
  rcases hdom with ⟨a1, a2⟩ | ⟨a1, a2⟩
  · exact .inl ⟨hH.trans a1, hT.trans a2⟩
  · exact .inr ⟨hH.trans a1, hT.trans a2⟩

/-! ## 3. Exact factorization of TriMatch and reduction to groupPairsValues -/

lemma col_pair_sum_le_one {n : ℕ} (p : Die n → I) (t : Table n) {x y : Fin n} (hxy : x ≠ y) :
    col p t {x, y} true + col p t {x, y} false ≤ 1 := by
  unfold col avg
  rw [← Finset.sum_add_distrib]
  calc
    ∑ z, (mass p z * unanimous t {x, y} true z + mass p z * unanimous t {x, y} false z)
      ≤ ∑ z, mass p z * 1 := by
        apply Finset.sum_le_sum; intro z _
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (mass_good p z)
        unfold unanimous
        rw [Finset.prod_pair hxy, Finset.prod_pair hxy]
        simp only [face, Bool.false_eq_true, ↓reduceIte]
        have hx := (t x fun d => z d.val).property
        have hy := (t y fun d => z d.val).property
        nlinarith only [hx.1, hx.2, hy.1, hy.2]
    _ = 1 := by simpa [avg] using avg_one p

lemma col_union_sep {n : ℕ} (p : Die n → I) (t : Table n) {A B : Finset (Fin n)}
    (hAB : Disjoint A B) (hn : ∀ i ∈ A, ∀ j ∈ B, ¬ Adj p i j) (b : Bool) :
    col p t (A ∪ B) b = col p t A b * col p t B b := by
  have he (z : Outcome n) : unanimous t (A ∪ B) b z = unanimous t A b z * unanimous t B b z := by
    unfold unanimous; exact Finset.prod_union hAB
  have hrec : ∀ (k : ℕ) (q : Die n → I), (live q).card = k →
      (∀ i ∈ A, ∀ j ∈ B, ¬ Adj q i j) →
      avg q (fun z => unanimous t A b z * unanimous t B b z) =
      avg q (unanimous t A b) * avg q (unanimous t B b) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro q hqk hq
      by_cases h0 : live q = ∅
      · obtain ⟨z, hz⟩ := pure_law h0; simp only [hz]
      obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      have hq_pin (s : Bool) : ∀ i ∈ A, ∀ j ∈ B, ¬ Adj (pin q d s) i j := by
        intro i hi j hj ⟨e, he, hie, hje, hne⟩
        have he' : e ∈ live q := by
          by_cases hed : e = d
          · subst e; cases s <;> simp [pin, mem_live] at he
          · simpa [pin, mem_live, Function.update_of_ne hed] using he
        exact hq i hi j hj ⟨e, he', hie, hje, hne⟩
      have hIH (s : Bool) := ih (live (pin q d s)).card (hqk ▸ pin_live hd s) (pin q d s) rfl (hq_pin s)
      rw [avg_split q d, hIH false, hIH true]
      have hread (C : Finset (Fin n)) (hC : Disjoint C d.val) (s : Bool) :
          avg (pin q d s) (unanimous t C b) = avg q (unanimous t C b) := by
        apply reads_pin_avg (A := C) _ q hC s
        intro z u hzu
        unfold unanimous
        apply Finset.prod_congr rfl; intro i hi
        exact congrArg (face b) (congrArg (t i) (funext fun e => hzu e.val ⟨i, hi, e.property⟩))
      by_cases hA : Disjoint A d.val
      · rw [hread A hA false, hread A hA true, avg_split q d (unanimous t B b)]; ring
      · have hB : Disjoint B d.val := by
          apply Finset.disjoint_left.mpr; intro j hj hjd
          obtain ⟨i, hi, hid⟩ := Finset.not_disjoint_iff.mp hA
          have hne : i ≠ j := fun heq => Finset.disjoint_left.mp hAB hi (heq ▸ hj)
          exact hq i hi j hj ⟨d, hd, hid, hjd, hne⟩
        rw [hread B hB false, hread B hB true, avg_split q d (unanimous t A b)]; ring
  unfold col
  rw [show unanimous t (A ∪ B) b = fun z => unanimous t A b z * unanimous t B b z from funext he]
  exact hrec (live p).card p rfl hn

lemma match_peel_bound {n : ℕ} (p : Die n → I) (t : Table n) {S R : Finset (Fin n)}
    (hRS : R ⊆ S) (hdeg : ∀ x ∈ R, (adjSet p S x).card = 1)
    (hsep : ∀ x ∈ R, ∀ y ∈ S \ R, ¬ Adj p x y) (a : I) (k : ℕ) :
    ∃ (u : I) (r : ℕ), R.card = 2 * r ∧ ∀ b,
      prob a b ^ k * col p t R b ≤ prob u b ^ (k + r) := by
  by_cases h0 : R = ∅
  · subst R
    refine ⟨a, 0, by simp, fun b => ?_⟩
    have : col p t ∅ b = 1 := by
      change avg p (unanimous t ∅ b) = 1
      have he : unanimous t ∅ b = fun _ => (1 : ℝ) := funext fun _ => by simp [unanimous]
      rw [he, avg_one]
    rw [this, mul_one, add_zero]
  obtain ⟨x, hxR⟩ := Finset.nonempty_iff_ne_empty.mpr h0
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp (hdeg x hxR)
  have hy_mem : y ∈ adjSet p S x := by rw [hy_eq]; simp
  obtain ⟨hyS, hxy⟩ := mem_adjSet.mp hy_mem
  have hyR : y ∈ R := by
    by_contra hyn
    exact hsep x hxR y (Finset.mem_sdiff.mpr ⟨hyS, hyn⟩) hxy
  have hy_eq_nbr : adjSet p S y = {x} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.singleton_subset_iff.mpr (mem_adjSet.mpr ⟨hRS hxR, hxy.symm⟩)
    · rw [hdeg y hyR, Finset.card_singleton]
  let R' := R \ {x, y}
  have hsub : {x, y} ⊆ R := Finset.insert_subset hxR (Finset.singleton_subset_iff.mpr hyR)
  have hR_eq : {x, y} ∪ R' = R := Finset.union_sdiff_of_subset hsub
  have hdisj : Disjoint {x, y} R' := Finset.disjoint_sdiff
  have hpair_sep : ∀ i ∈ ({x, y} : Finset (Fin n)), ∀ j ∈ R', ¬ Adj p i j := by
    intro i hi j hj hadj
    have hjR : j ∈ R := (Finset.mem_sdiff.mp hj).1
    have hjn : j ∉ ({x, y} : Finset (Fin n)) := (Finset.mem_sdiff.mp hj).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hjn
    push Not at hjn
    rcases hi with hi_eq | hi_eq
    · rw [hi_eq] at hadj
      have hm : j ∈ adjSet p S x := mem_adjSet.mpr ⟨hRS hjR, hadj⟩
      rw [hy_eq, Finset.mem_singleton] at hm; exact hjn.2 hm
    · rw [hi_eq] at hadj
      have hm : j ∈ adjSet p S y := mem_adjSet.mpr ⟨hRS hjR, hadj⟩
      rw [hy_eq_nbr, Finset.mem_singleton] at hm; exact hjn.1 hm
  have hR'_sep : ∀ i ∈ R', ∀ j ∈ S \ R', ¬ Adj p i j := by
    intro i hi j hj hadj
    obtain ⟨hjS, hjn⟩ := Finset.mem_sdiff.mp hj
    by_cases hjR : j ∈ R
    · have hjp : j ∈ ({x, y} : Finset (Fin n)) := by
        by_contra hc; exact hjn (Finset.mem_sdiff.mpr ⟨hjR, hc⟩)
      exact hpair_sep j hjp i hi hadj.symm
    · exact hsep i (Finset.mem_sdiff.mp hi).1 j (Finset.mem_sdiff.mpr ⟨hjS, hjR⟩) hadj
  have hR'_card : R'.card < R.card := by
    have hcard_eq : R'.card + ({x, y} : Finset (Fin n)).card = R.card :=
      Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_pair hxy.ne] at hcard_eq
    omega
  have hsum := col_pair_sum_le_one p t hxy.ne
  let c : I := ⟨col p t {x, y} true, col_nn _ _ _ _,
    by linarith only [hsum, col_nn p t {x, y} false]⟩
  have hpair_le (b : Bool) : col p t {x, y} b ≤ prob c b := by
    cases b
    · simp only [prob, Bool.false_eq_true, ↓reduceIte, c]; linarith only [hsum]
    · simp only [prob, ↓reduceIte, c]; exact le_rfl
  obtain ⟨u1, hu1⟩ := equalize a c k
  obtain ⟨u, r, hr, hdom⟩ := match_peel_bound p t (Finset.sdiff_subset.trans hRS)
    (fun z hz => hdeg z (Finset.mem_sdiff.mp hz).1) hR'_sep u1 (k + 1)
  refine ⟨u, r + 1, ?_, fun b => ?_⟩
  · have := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_pair hxy.ne] at this
    omega
  · rw [← hR_eq, col_union_sep p t hdisj hpair_sep b]
    calc
      prob a b ^ k * (col p t {x, y} b * col p t R' b)
        = (prob a b ^ k * col p t {x, y} b) * col p t R' b := by ring
      _ ≤ (prob a b ^ k * prob c b) * col p t R' b :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hpair_le b) (pow_nonneg (prob_nonneg a b) k))
            (col_nn _ _ _ _)
      _ ≤ prob u1 b ^ (k + 1) * col p t R' b :=
          mul_le_mul_of_nonneg_right (hu1 b) (col_nn _ _ _ _)
      _ ≤ prob u b ^ (k + 1 + r) := hdom b
      _ = prob u b ^ (k + (r + 1)) := by congr 1; omega
termination_by R.card

theorem tri_match_le_greatest {n m m' k : ℕ} (p : Die n → I) (t : Table n)
    {S : Finset (Fin n)} (hs : n = S.card + 2 * k) (hS : S.card = 2 * m' + 3)
    (hm : m = (n - 3) / 2) (htm : TriMatch p S) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues m) w) :
    floorPay p t S k a ≤ w := by
  obtain ⟨T, hTS, hT3, _, hsep, hdeg⟩ := htm
  let R := S \ T
  have hTR_union : T ∪ R = S := Finset.union_sdiff_of_subset hTS
  have hTR_disj : Disjoint T R := Finset.disjoint_sdiff
  have hR_sep : ∀ x ∈ R, ∀ y ∈ S \ R, ¬ Adj p x y := by
    intro x hx y hy hadj
    obtain ⟨hyS, hyn⟩ := Finset.mem_sdiff.mp hy
    have hyT : y ∈ T := by by_contra hc; exact hyn (Finset.mem_sdiff.mpr ⟨hyS, hc⟩)
    exact hsep y hyT x hx hadj.symm
  obtain ⟨u, r, hr, hmatch⟩ := match_peel_bound p t Finset.sdiff_subset hdeg hR_sep a k
  have hkm : k + r = m := by
    have := Finset.card_sdiff_add_card_eq_card hTS
    omega
  rw [hkm] at hmatch
  have hfac (b : Bool) : prob a b ^ k * col p t S b ≤ prob u b ^ m * col p t T b := by
    rw [← hTR_union, col_union_sep p t hTR_disj hsep b]
    calc
      prob a b ^ k * (col p t T b * col p t R b)
        = (prob a b ^ k * col p t R b) * col p t T b := by ring
      _ ≤ prob u b ^ m * col p t T b := mul_le_mul_of_nonneg_right (hmatch b) (col_nn _ _ _ _)
  obtain ⟨x, hx, htri⟩ := col_tri_pareto p t hT3
  have hmin : floorPay p t S k a ≤ min ((u : ℝ) ^ m * col p t T true) ((1 - (u : ℝ)) ^ m * col p t T false) :=
    min_le_min (hfac true) (hfac false)
  apply hmin.trans
  rcases htri with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hmem : min (x ^ 3 * (u : ℝ) ^ m) ((1 - x) ^ 2 * (1 + 2 * x) * (1 - (u : ℝ)) ^ m) ∈
        groupPairsValues m := by
      refine ⟨1 - x, ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩, (u : ℝ), u.property, ?_⟩
      congr 1 <;> ring
    have hle := min_le_min
      (mul_le_mul_of_nonneg_left h1 (pow_nonneg u.property.1 m))
      (mul_le_mul_of_nonneg_left h2 (pow_nonneg (sub_nonneg.mpr u.property.2) m))
    calc
      min ((u : ℝ) ^ m * col p t T true) ((1 - (u : ℝ)) ^ m * col p t T false)
        ≤ min ((u : ℝ) ^ m * x ^ 3) ((1 - (u : ℝ)) ^ m * ((1 - x) ^ 2 * (1 + 2 * x))) := hle
      _ = min (x ^ 3 * (u : ℝ) ^ m) ((1 - x) ^ 2 * (1 + 2 * x) * (1 - (u : ℝ)) ^ m) := by
          congr 1 <;> ring
      _ ≤ w := hw.2 hmem
  · have hmem : min (x ^ 3 * (1 - (u : ℝ)) ^ m) ((1 - x) ^ 2 * (1 + 2 * x) * (u : ℝ) ^ m) ∈
        groupPairsValues m := by
      refine ⟨1 - x, ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩,
        1 - (u : ℝ), ⟨sub_nonneg.mpr u.property.2, sub_le_self _ u.property.1⟩, ?_⟩
      congr 1 <;> ring
    have hle := min_le_min
      (mul_le_mul_of_nonneg_left h1 (pow_nonneg u.property.1 m))
      (mul_le_mul_of_nonneg_left h2 (pow_nonneg (sub_nonneg.mpr u.property.2) m))
    calc
      min ((u : ℝ) ^ m * col p t T true) ((1 - (u : ℝ)) ^ m * col p t T false)
        ≤ min ((u : ℝ) ^ m * ((1 - x) ^ 2 * (1 + 2 * x))) ((1 - (u : ℝ)) ^ m * x ^ 3) := hle
      _ = min (x ^ 3 * (1 - (u : ℝ)) ^ m) ((1 - x) ^ 2 * (1 + 2 * x) * (u : ℝ) ^ m) := by
          rw [min_comm]; congr 1 <;> ring
      _ ≤ w := hw.2 hmem

/-! ## 4. Main consequences for all odd n ≥ 5 and for 7 players -/

/-- Any surviving subset S of odd size 2m'+3 with floorPay > max groupPairsValues m
is Hall-free and has at least m'+4 live internal edges. -/
theorem odd_liveIn_ge_of_gt {n m m' k : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (hS : S.card = 2 * m' + 3)
    (hm : m = (n - 3) / 2) {w : ℝ} (hw : IsGreatest (groupPairsValues m) w)
    (a : I) (hgt : w < floorPay p t S k a) :
    HallFree p S ∧ m' + 4 ≤ (liveIn p S).card := by
  have hw_low : (7 / 27 : ℝ) * (1 / 2 : ℝ) ^ m ≤ w := hw.2 (seven_twenty_seven_mem m)
  have hh : HallFree p S := hall_free_of_ge ho (by omega) p t hs a (by rw [← hm]; exact hw_low.trans hgt.le)
  refine ⟨hh, ?_⟩
  by_contra! hlt
  have htm := (odd_sparse_classify p S hS hh (by omega)).2
  exact (tri_match_le_greatest p t hs hS hm htm a hw).not_gt hgt

/-- Closure of |S| ≤ 3 in SignedPair.Witness for every odd n ≥ 5 (reducing H1 to |S| = 5). -/
theorem witness_card_ge_five {n k : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w)
    (hgt : w < floorPay p t S k a) :
    5 ≤ S.card := by
  have hoddS : Odd S.card := by
    obtain ⟨m, rfl⟩ := ho
    exact ⟨m - k, by omega⟩
  by_contra! hlt
  obtain ⟨q, hq⟩ := hoddS
  have h13 : S.card = 1 ∨ S.card = 3 := by omega
  rcases h13 with h1 | h3
  · have hw_low : (7 / 27 : ℝ) * (1 / 2 : ℝ) ^ ((n - 3) / 2) ≤ w :=
      hw.2 (seven_twenty_seven_mem ((n - 3) / 2))
    exact ((size_one_lt ho (by omega) p t hs h1 a).trans_le hw_low).not_gt hgt
  · have hcard : (liveIn p S).card ≤ 3 := by
      have hsub : (liveIn p S).image Subtype.val ⊆ S.powersetCard 2 := by
        intro x hx
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hd).2, d.property⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_powersetCard, h3] at this
      exact this
    have hge := (odd_liveIn_ge_of_gt ho hn p t hs (m' := 0) (by omega) rfl hw a hgt).2
    omega

/-- Global minimum live-edge bound for every strict odd-n counterexample. -/
theorem odd_global_edges_ge {n : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (p : Die n → I) (t : Table n) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w)
    (hgt : w < min (headPoly p t) (tailPoly p t)) :
    HallFree p Finset.univ ∧ (n - 3) / 2 + 4 ≤ (live p).card := by
  have hfp : floorPay p t Finset.univ 0 0 = min (headPoly p t) (tailPoly p t) := by
    simp [floorPay, col, unanimous, headPoly, tailPoly, avg, face]
  have hs : n = (Finset.univ : Finset (Fin n)).card + 2 * 0 := by simp
  have hS : (Finset.univ : Finset (Fin n)).card = 2 * ((n - 3) / 2) + 3 := by
    obtain ⟨m, rfl⟩ := ho; simp; omega
  have h := odd_liveIn_ge_of_gt ho hn p t hs hS rfl hw 0 (hfp.symm ▸ hgt)
  have heq : liveIn p Finset.univ = live p := by
    ext d; simp [liveIn]
  rwa [heq] at h


end
end TriMatch
namespace LeafPeel
open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch
noncomputable section

/-- Peeling a degree-1 vertex `a ∈ S` together with its unique live neighbor `b ∈ S`:
the marginal head probability of `a` upper-bounds both unanimity columns even if `b`
has arbitrary live edges to `S \ {a, b}`. -/
lemma leaf_pair_bound {n : ℕ} (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    {a b : Fin n} (ha : a ∈ S) (_hb : b ∈ S) (_hab : a ≠ b)
    (hdeg : adjSet p S a = {b}) :
    let α : I := ⟨avg p (fun z => face true (t a fun d => z d.val)),
      avg_face_range p t true a⟩
    ∀ bl : Bool, col p t S bl ≤ prob α bl * col p t (S \ {a, b}) bl := by
  intro α bl
  let S' := S \ {a, b}
  have haS' : a ∉ S' := by simp [S']
  have hsub : insert a S' ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, S', Finset.mem_sdiff] at hx
    rcases hx with rfl | ⟨hxS, _⟩ <;> assumption
  have hsep : ∀ i ∈ ({a} : Finset (Fin n)), ∀ j ∈ S', ¬ Adj p i j := by
    intro i hi j hj hadj
    simp only [Finset.mem_singleton] at hi
    subst i
    have hm : j ∈ adjSet p S a := mem_adjSet.mpr ⟨(Finset.mem_sdiff.mp hj).1, hadj⟩
    rw [hdeg, Finset.mem_singleton] at hm
    exact (Finset.mem_sdiff.mp hj).2 (by simp [hm])
  have hcol1 : col p t {a} bl = prob α bl := by
    have hun : unanimous t {a} bl = fun z => face bl (t a fun d => z d.val) := by
      funext z; simp [unanimous]
    change avg p (unanimous t {a} bl) = prob α bl
    rw [hun]
    cases bl
    · simp only [prob, Bool.false_eq_true, ↓reduceIte, α]
      exact avg_face_compl p t a
    · simp only [prob, ↓reduceIte, α]
  have hdisj : Disjoint ({a} : Finset (Fin n)) S' := Finset.disjoint_singleton_left.mpr haS'
  have hunion : ({a} : Finset (Fin n)) ∪ S' = insert a S' := Finset.singleton_union a S'
  calc
    col p t S bl ≤ col p t (insert a S') bl := col_mono p t hsub bl
    _ = col p t ({a} ∪ S') bl := by rw [hunion]
    _ = col p t {a} bl * col p t S' bl := col_union_sep p t hdisj hsep bl
    _ = prob α bl * col p t S' bl := by rw [hcol1]

/-- Any leaf `a ∈ S` (degree 1 in `S`) can be peeled with its unique neighbor `b ∈ S`
without lowering `floorPay`, moving from `(S, k)` to `(S \ {a, b}, k + 1)`. -/
theorem leaf_peel {n k : ℕ} (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hdeg : adjSet p S a = {b}) (r : I) :
    ∃ u : I, floorPay p t S k r ≤ floorPay p t (S \ {a, b}) (k + 1) u := by
  let α : I := ⟨avg p (fun z => face true (t a fun d => z d.val)),
    avg_face_range p t true a⟩
  have hbd := leaf_pair_bound p t ha hb hab hdeg
  obtain ⟨u, hu⟩ := equalize r α k
  refine ⟨u, min_le_min ?_ ?_⟩
  · calc
      (r : ℝ) ^ k * col p t S true
        ≤ (r : ℝ) ^ k * ((α : ℝ) * col p t (S \ {a, b}) true) :=
          mul_le_mul_of_nonneg_left (hbd true) (pow_nonneg r.property.1 k)
      _ = ((r : ℝ) ^ k * (α : ℝ)) * col p t (S \ {a, b}) true := by ring
      _ ≤ (u : ℝ) ^ (k + 1) * col p t (S \ {a, b}) true :=
          mul_le_mul_of_nonneg_right (hu true) (col_nn _ _ _ _)
  · calc
      (1 - (r : ℝ)) ^ k * col p t S false
        ≤ (1 - (r : ℝ)) ^ k * ((1 - (α : ℝ)) * col p t (S \ {a, b}) false) :=
          mul_le_mul_of_nonneg_left (hbd false) (pow_nonneg (sub_nonneg.mpr r.property.2) k)
      _ = ((1 - (r : ℝ)) ^ k * (1 - (α : ℝ))) * col p t (S \ {a, b}) false := by ring
      _ ≤ (1 - (u : ℝ)) ^ (k + 1) * col p t (S \ {a, b}) false :=
          mul_le_mul_of_nonneg_right (hu false) (col_nn _ _ _ _)

end
end LeafPeel
namespace OddConnected
open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch

noncomputable section

/-- Combine `k` detached pairs at bias `a` and `r` detached pairs at bias `c` into
`k + r` detached pairs at a single common bias `u`. -/
theorem equalize_many (a c : I) (k r : ℕ) :
    ∃ u : I, ∀ b : Bool, (prob a b) ^ k * (prob c b) ^ r ≤ (prob u b) ^ (k + r) := by
  induction r generalizing a k with
  | zero =>
    exact ⟨a, fun b => by simp⟩
  | succ r ih =>
    obtain ⟨v, hv⟩ := equalize a c k
    obtain ⟨u, hu⟩ := ih v (k + 1)
    refine ⟨u, fun b => ?_⟩
    have hstep : (prob a b) ^ k * (prob c b) ^ (r + 1) =
        ((prob a b) ^ k * prob c b) * (prob c b) ^ r := by rw [pow_succ']; ring
    have h1 : ((prob a b) ^ k * prob c b) * (prob c b) ^ r ≤
        (prob v b) ^ (k + 1) * (prob c b) ^ r :=
      mul_le_mul_of_nonneg_right (hv b) (pow_nonneg (prob_nonneg c b) r)
    have h2 : (prob v b) ^ (k + 1) * (prob c b) ^ r ≤ (prob u b) ^ (k + 1 + r) := hu b
    rw [hstep, show k + (r + 1) = k + 1 + r by omega]
    exact h1.trans h2

/-- Finite AM-GM in product form: for nonnegative `f : α → ℝ` on a nonempty `Finset s`,
`∏ i ∈ s, f i ≤ ((∑ i ∈ s, f i) / s.card) ^ s.card`. -/
lemma prod_le_avg_pow {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, f i ≤ ((∑ i ∈ s, f i) / (s.card : ℝ)) ^ s.card := by
  have hc_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  let w : α → ℝ := fun _ => (1 : ℝ) / (s.card : ℝ)
  have hw_nn : ∀ i ∈ s, 0 ≤ w i := fun _ _ => by dsimp only [w]; positivity
  have hw_sum : ∑ i ∈ s, w i = 1 := by
    simp only [w, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have ham := Real.geom_mean_le_arith_mean_weighted s w f hw_nn hw_sum hf
  have hlhs : ∏ i ∈ s, f i ^ w i = (∏ i ∈ s, f i) ^ ((1 : ℝ) / (s.card : ℝ)) := by
    rw [Real.finsetProd_rpow s f hf]
  have hrhs : ∑ i ∈ s, w i * f i = (∑ i ∈ s, f i) / (s.card : ℝ) := by
    simp only [w, one_div]
    rw [← Finset.mul_sum, div_eq_inv_mul]
  rw [hlhs, hrhs] at ham
  have hprod_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hf
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nn _) ham s.card
  have hrpow : ((∏ i ∈ s, f i) ^ ((1 : ℝ) / (s.card : ℝ))) ^ s.card = ∏ i ∈ s, f i := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nn]
    have : ((1 : ℝ) / (s.card : ℝ)) * (s.card : ℝ) = 1 := by field_simp
    rw [this, Real.rpow_one]
  rwa [hrpow] at hpow

/-- Average marginal head probability over a nonempty set of players lies in `I`. -/
private def avgBias {n : ℕ} (p : Die n → I) (t : Table n) (A : Finset (Fin n)) (hA : A.Nonempty) : I :=
  ⟨(∑ i ∈ A, avg p (fun z => face true (t i fun d => z d.val))) / (A.card : ℝ), by
    have hc_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (avg_face_range p t true i).1) hc_pos.le, ?_⟩
    rw [div_le_one hc_pos]
    calc ∑ i ∈ A, avg p (fun z => face true (t i fun d => z d.val))
        ≤ ∑ _i ∈ A, (1 : ℝ) := Finset.sum_le_sum fun i _ => (avg_face_range p t true i).2
      _ = (A.card : ℝ) := by simp⟩

/-- Both Heads and Tails products of marginals over `A` are bounded by `prob (avgBias) b ^ A.card`. -/
lemma prod_avg_face_le {n : ℕ} (p : Die n → I) (t : Table n) (A : Finset (Fin n))
    (hA : A.Nonempty) (b : Bool) :
    ∏ i ∈ A, avg p (fun z => face b (t i fun d => z d.val)) ≤
      (prob (avgBias p t A hA) b) ^ A.card := by
  have hc_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have h1 := prod_le_avg_pow A hA (fun i => avg p (fun z => face b (t i fun d => z d.val)))
    (fun i _ => (avg_face_range p t b i).1)
  refine h1.trans_eq (congrArg (· ^ A.card) ?_)
  cases b
  · simp only [prob, Bool.false_eq_true, ↓reduceIte, avgBias]
    simp_rw [avg_face_compl p t]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sub_div, div_self hc_pos.ne']
  · simp only [prob, ↓reduceIte, avgBias]

/-- Two-sided Finner bound for any even-sized team `A` (`|A| = 2r`):
`col p t A b ≤ (prob u b) ^ r` simultaneously for both `b = true` and `b = false`. -/
theorem even_col_le {n : ℕ} (p : Die n → I) (t : Table n) {A : Finset (Fin n)}
    {r : ℕ} (hr : 0 < r) (hA : A.card = 2 * r) :
    ∃ u : I, ∀ b : Bool, col p t A b ≤ (prob u b) ^ r := by
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨avgBias p t A hAne, fun b => ?_⟩
  have hsq : (col p t A b) ^ 2 ≤ ((prob (avgBias p t A hAne) b) ^ r) ^ 2 := by
    calc (col p t A b) ^ 2
        ≤ ∏ i ∈ A, avg p (fun z => face b (t i fun d => z d.val)) := col_sq_le_prod p t A b
      _ ≤ (prob (avgBias p t A hAne) b) ^ A.card := prod_avg_face_le p t A hAne b
      _ = ((prob (avgBias p t A hAne) b) ^ r) ^ 2 := by rw [hA, mul_comm, pow_mul]
  have hnn : 0 ≤ (prob (avgBias p t A hAne) b) ^ r := pow_nonneg (prob_nonneg _ b) r
  have hc_nn : 0 ≤ col p t A b := col_nn p t A b
  nlinarith [sq_nonneg (col p t A b - (prob (avgBias p t A hAne) b) ^ r)]

/-- Even-component bound: if `A` (`|A| = 2r`, `r > 0`) has no live edge to `B`,
then `col p t (A ∪ B) b ≤ (prob u b) ^ r * col p t B b` for both `b`. -/
theorem even_comp_bound {n : ℕ} (p : Die n → I) (t : Table n) {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (hsep : ∀ i ∈ A, ∀ j ∈ B, ¬ Adj p i j)
    {r : ℕ} (hr : 0 < r) (hA : A.card = 2 * r) :
    ∃ u : I, ∀ b : Bool, col p t (A ∪ B) b ≤ (prob u b) ^ r * col p t B b := by
  obtain ⟨u, hu⟩ := even_col_le p t hr hA
  refine ⟨u, fun b => ?_⟩
  rw [col_union_sep p t hdisj hsep b]
  exact mul_le_mul_of_nonneg_right (hu b) (col_nn p t B b)

/-- Even-component peeling: peeling a live-disconnected even component `A` (`|A| = 2r`)
from `S = A ∪ B` never lowers `floorPay`, moving from `(A ∪ B, k)` to `(B, k + r)`. -/
theorem even_comp_peel {n k r : ℕ} (p : Die n → I) (t : Table n) {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (hsep : ∀ i ∈ A, ∀ j ∈ B, ¬ Adj p i j)
    (hr : 0 < r) (hA : A.card = 2 * r) (a : I) :
    ∃ u : I, floorPay p t (A ∪ B) k a ≤ floorPay p t B (k + r) u := by
  obtain ⟨c, hc⟩ := even_comp_bound p t hdisj hsep hr hA
  obtain ⟨u, hu⟩ := equalize_many a c k r
  refine ⟨u, min_le_min ?_ ?_⟩
  · calc (a : ℝ) ^ k * col p t (A ∪ B) true
        ≤ (a : ℝ) ^ k * ((c : ℝ) ^ r * col p t B true) :=
          mul_le_mul_of_nonneg_left (hc true) (pow_nonneg a.property.1 k)
      _ = ((prob a true) ^ k * (prob c true) ^ r) * col p t B true := by simp [prob, mul_assoc]
      _ ≤ (prob u true) ^ (k + r) * col p t B true :=
          mul_le_mul_of_nonneg_right (hu true) (col_nn p t B true)
      _ = (u : ℝ) ^ (k + r) * col p t B true := by simp [prob]
  · calc (1 - (a : ℝ)) ^ k * col p t (A ∪ B) false
        ≤ (1 - (a : ℝ)) ^ k * ((1 - (c : ℝ)) ^ r * col p t B false) :=
          mul_le_mul_of_nonneg_left (hc false) (pow_nonneg (sub_nonneg.mpr a.property.2) k)
      _ = ((prob a false) ^ k * (prob c false) ^ r) * col p t B false := by simp [prob, mul_assoc]
      _ ≤ (prob u false) ^ (k + r) * col p t B false :=
          mul_le_mul_of_nonneg_right (hu false) (col_nn p t B false)
      _ = (1 - (u : ℝ)) ^ (k + r) * col p t B false := by simp [prob]

/-- Tight-Hall bound: for any nonempty independent set `Iset ⊆ S` whose internal neighbors
all lie in `C ⊆ S`, `col p t S b ≤ (prob u b) ^ Iset.card * col p t (S \ (Iset ∪ C)) b`. -/
theorem hall_eq_bound {n : ℕ} (p : Die n → I) (t : Table n) {S Iset C : Finset (Fin n)}
    (hI : Iset ⊆ S) (hI_ne : Iset.Nonempty)
    (hII : ∀ i ∈ Iset, ∀ j ∈ Iset, ¬ Adj p i j)
    (hN : ∀ i ∈ Iset, ∀ j ∈ S, Adj p i j → j ∈ C) :
    ∃ u : I, ∀ b : Bool, col p t S b ≤ (prob u b) ^ Iset.card * col p t (S \ (Iset ∪ C)) b := by
  let B := S \ (Iset ∪ C)
  have hdisj : Disjoint Iset B := Finset.disjoint_left.mpr fun x hx hB =>
    (Finset.mem_sdiff.mp hB).2 (Finset.mem_union_left _ hx)
  have hsub : Iset ∪ B ⊆ S := Finset.union_subset hI Finset.sdiff_subset
  have hIB : ∀ i ∈ Iset, ∀ j ∈ B, ¬ Adj p i j := fun i hi j hj hij =>
    (Finset.mem_sdiff.mp hj).2 (Finset.mem_union_right _ (hN i hi j (Finset.mem_sdiff.mp hj).1 hij))
  refine ⟨avgBias p t Iset hI_ne, fun b => ?_⟩
  have hcol_IB : col p t (Iset ∪ B) b =
      (∏ i ∈ Iset, avg p (fun z => face b (t i fun d => z d.val))) * col p t B b := by
    unfold col
    have hun : unanimous t (Iset ∪ B) b =
        fun z => (∏ i ∈ Iset, face b (t i fun d => z d.val)) * unanimous t B b z := by
      funext z; unfold unanimous; exact Finset.prod_union hdisj
    rw [hun]
    exact indep_avg p hdisj hII hIB _
      (fun i _ z u hz => congrArg (face b) (congrArg (t i)
        (funext fun d => hz d.val ⟨i, Finset.mem_singleton_self _, d.property⟩)))
      (fun z u hz => Finset.prod_congr rfl fun r hr => congrArg (face b) (congrArg (t r)
        (funext fun d => hz d.val ⟨r, hr, d.property⟩)))
  calc col p t S b
      ≤ col p t (Iset ∪ B) b := col_mono p t hsub b
    _ = (∏ i ∈ Iset, avg p (fun z => face b (t i fun d => z d.val))) * col p t B b := hcol_IB
    _ ≤ (prob (avgBias p t Iset hI_ne) b) ^ Iset.card * col p t B b :=
        mul_le_mul_of_nonneg_right (prod_avg_face_le p t Iset hI_ne b) (col_nn p t B b)

/-- Tight-Hall peeling: peeling an independent set `Iset ⊆ S` together with a cover `C ⊆ S`
of its internal neighborhood never lowers `floorPay`, moving from `(S, k)` to
`(S \ (Iset ∪ C), k + |Iset|)`. When `|C| = |Iset|`, `|S \ (Iset ∪ C)| + 2*(k + |Iset|) = n`. -/
theorem hall_eq_peel {n k : ℕ} (p : Die n → I) (t : Table n) {S Iset C : Finset (Fin n)}
    (hI : Iset ⊆ S) (hI_ne : Iset.Nonempty)
    (hII : ∀ i ∈ Iset, ∀ j ∈ Iset, ¬ Adj p i j)
    (hN : ∀ i ∈ Iset, ∀ j ∈ S, Adj p i j → j ∈ C) (a : I) :
    ∃ u : I, floorPay p t S k a ≤ floorPay p t (S \ (Iset ∪ C)) (k + Iset.card) u := by
  obtain ⟨c, hc⟩ := hall_eq_bound p t hI hI_ne hII hN
  obtain ⟨u, hu⟩ := equalize_many a c k Iset.card
  refine ⟨u, min_le_min ?_ ?_⟩
  · calc (a : ℝ) ^ k * col p t S true
        ≤ (a : ℝ) ^ k * ((c : ℝ) ^ Iset.card * col p t (S \ (Iset ∪ C)) true) :=
          mul_le_mul_of_nonneg_left (hc true) (pow_nonneg a.property.1 k)
      _ = ((prob a true) ^ k * (prob c true) ^ Iset.card) * col p t (S \ (Iset ∪ C)) true := by
          simp [prob, mul_assoc]
      _ ≤ (prob u true) ^ (k + Iset.card) * col p t (S \ (Iset ∪ C)) true :=
          mul_le_mul_of_nonneg_right (hu true) (col_nn p t _ true)
      _ = (u : ℝ) ^ (k + Iset.card) * col p t (S \ (Iset ∪ C)) true := by simp [prob]
  · calc (1 - (a : ℝ)) ^ k * col p t S false
        ≤ (1 - (a : ℝ)) ^ k * ((1 - (c : ℝ)) ^ Iset.card * col p t (S \ (Iset ∪ C)) false) :=
          mul_le_mul_of_nonneg_left (hc false) (pow_nonneg (sub_nonneg.mpr a.property.2) k)
      _ = ((prob a false) ^ k * (prob c false) ^ Iset.card) * col p t (S \ (Iset ∪ C)) false := by
          simp [prob, mul_assoc]
      _ ≤ (prob u false) ^ (k + Iset.card) * col p t (S \ (Iset ∪ C)) false :=
          mul_le_mul_of_nonneg_right (hu false) (col_nn p t _ false)
      _ = (1 - (u : ℝ)) ^ (k + Iset.card) * col p t (S \ (Iset ∪ C)) false := by simp [prob]

/-- Helper: if `S` beats `w_m`, any live-disconnected even component `A` (`|A| = 2r`, `r > 0`)
leaves a strictly smaller witness `B` (`|B| ≥ 5`) beating `w_m` with `k + r` detached pairs. -/
theorem even_comp_reduces {n k r : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (p : Die n → I) (t : Table n) {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (hsep : ∀ i ∈ A, ∀ j ∈ B, ¬ Adj p i j)
    (hr : 0 < r) (hA : A.card = 2 * r) (hs : n = (A ∪ B).card + 2 * k)
    (a : I) {w : ℝ} (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w)
    (hgt : w < floorPay p t (A ∪ B) k a) :
    5 ≤ B.card ∧ ∃ u : I, w < floorPay p t B (k + r) u := by
  obtain ⟨u, hu⟩ := even_comp_peel p t hdisj hsep hr hA a
  have hcard_u : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
  have hB_gt : w < floorPay p t B (k + r) u := hgt.trans_le hu
  have hB5 := witness_card_ge_five ho hn p t (S := B) (k := k + r) (by omega) u hw hB_gt
  exact ⟨hB5, u, hB_gt⟩

/-- **Connectedness of 5-player witnesses** (all odd `n = 5 + 2k ≥ 5`):
no 5-player witness beating `max groupPairsValues ((n - 3) / 2)` admits a nontrivial
live-disconnected partition `S = A ∪ B`. -/
theorem five_connected {n k : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (p : Die n → I) (t : Table n) {S A B : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (hS : S.card = 5)
    (hAB : S = A ∪ B) (hdisj : Disjoint A B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hsep : ∀ i ∈ A, ∀ j ∈ B, ¬ Adj p i j) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    floorPay p t S k a ≤ w := by
  by_contra! hgt
  rw [hAB] at hs hS hgt
  have hsum : A.card + B.card = 5 := by rw [← Finset.card_union_of_disjoint hdisj, hS]
  have hAp : 0 < A.card := hAne.card_pos
  have hBp : 0 < B.card := hBne.card_pos
  rcases Nat.even_or_odd A.card with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h5 := (even_comp_reduces ho hn p t hdisj hsep (r := r) (by omega) (by omega) hs a hw hgt).1
    omega
  · have hBeven : B.card = 2 * (2 - r) := by omega
    have hsep' : ∀ i ∈ B, ∀ j ∈ A, ¬ Adj p i j := fun i hi j hj h => hsep j hj i hi h.symm
    have hgt' : w < floorPay p t (B ∪ A) k a := by rwa [Finset.union_comm]
    have hs' : n = (B ∪ A).card + 2 * k := by rwa [Finset.union_comm]
    have h5 := (even_comp_reduces ho hn p t hdisj.symm hsep' (r := 2 - r) (by omega) hBeven hs' a hw hgt').1
    omega

/-- **Strict Hall for 5-player witnesses** (all odd `n = 5 + 2k ≥ 5`):
every nonempty independent set `Iset ⊆ S` has neighborhood `|N_S(Iset)| ≥ |Iset| + 1`. -/
theorem five_strict_hall {n k : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (p : Die n → I) (t : Table n) {S Iset C : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (hS : S.card = 5)
    (hI : Iset ⊆ S) (hC : C ⊆ S) (hI_ne : Iset.Nonempty)
    (hII : ∀ i ∈ Iset, ∀ j ∈ Iset, ¬ Adj p i j)
    (hN : ∀ i ∈ Iset, ∀ j ∈ S, Adj p i j → j ∈ C) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w)
    (hgt : w < floorPay p t S k a) :
    Iset.card + 1 ≤ C.card := by
  by_contra! hle
  let C' : Finset (Fin n) := C \ Iset
  have hC'_sub : C' ⊆ S := Finset.sdiff_subset.trans hC
  have hdisj : Disjoint Iset C' := Finset.disjoint_sdiff
  have hC'_le : C'.card ≤ Iset.card := (Finset.card_le_card Finset.sdiff_subset).trans (by omega)
  have hN' : ∀ i ∈ Iset, ∀ j ∈ S, Adj p i j → j ∈ C' := fun i hi j hj hij =>
    Finset.mem_sdiff.mpr ⟨hN i hi j hj hij, fun hjI => hII i hi j hjI hij⟩
  have hhh : HallFree p S :=
    (odd_liveIn_ge_of_gt ho hn p t hs (m' := 1) (by omega) rfl hw a hgt).1
  have hC'_ge : Iset.card ≤ C'.card := by
    by_contra! hlt
    exact hhh ⟨Iset, C', hI, hC'_sub, hdisj, hlt, hII, hN'⟩
  have hC'_eq : C'.card = Iset.card := le_antisymm hC'_le hC'_ge
  obtain ⟨u, hu⟩ := hall_eq_peel p t hI hI_ne hII hN' a
  let B := S \ (Iset ∪ C')
  have hIC_sub : Iset ∪ C' ⊆ S := Finset.union_subset hI hC'_sub
  have hIC_card : (Iset ∪ C').card = 2 * Iset.card := by
    rw [Finset.card_union_of_disjoint hdisj, hC'_eq]; omega
  have hB_card : B.card + 2 * Iset.card = S.card := by
    have := Finset.card_sdiff_add_card_eq_card hIC_sub
    dsimp only [B]; omega
  have hI_pos : 0 < Iset.card := hI_ne.card_pos
  have hB_gt : w < floorPay p t B (k + Iset.card) u := hgt.trans_le hu
  have hB5 := witness_card_ge_five ho hn p t (S := B) (k := k + Iset.card) (by omega) u hw hB_gt
  omega

/-- **Elimination of `3+4` and `1+6` disconnected 7-player splits** (all odd `n = 7 + 2k ≥ 7`):
if a 7-player witness `S` beating `w_m` splits as `S = A ∪ B` with no live edge between `A` and `B`
and `|A| = 2r > 0`, then necessarily `r = 1`, `|A| = 2`, `|B| = 5` (and `B` beats `w_m` with `k + 1` pairs). -/
theorem seven_even_comp_is_two {n k r : ℕ} (ho : Odd n) (hn : 7 ≤ n)
    (p : Die n → I) (t : Table n) {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (hsep : ∀ i ∈ A, ∀ j ∈ B, ¬ Adj p i j)
    (hr : 0 < r) (hA : A.card = 2 * r) (h7 : (A ∪ B).card = 7)
    (hs : n = (A ∪ B).card + 2 * k) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w)
    (hgt : w < floorPay p t (A ∪ B) k a) :
    r = 1 ∧ A.card = 2 ∧ B.card = 5 ∧ ∃ u : I, w < floorPay p t B (k + 1) u := by
  obtain ⟨hB5, u, hu⟩ := even_comp_reduces ho (by omega) p t hdisj hsep hr hA hs a hw hgt
  have hsum : A.card + B.card = 7 := by rw [← Finset.card_union_of_disjoint hdisj, h7]
  have hr1 : r = 1 := by omega
  subst hr1
  exact ⟨rfl, hA, by omega, u, hu⟩

/-- **Strict Hall for independent sets of size `≥ 2` in 7-player witnesses** (all odd `n = 7 + 2k ≥ 7`):
every independent set `Iset ⊆ S` with `2 ≤ |Iset|` has neighborhood `|N_S(Iset)| ≥ |Iset| + 1`.
This immediately eliminates all twin degree-2 pairs (`|I| = |N| = 2`, e.g., `C₄` with two opposite
degree-2 vertices) and all `|I| = |N| = 3` bipartite cuts at arbitrary edge counts. -/
theorem seven_strict_hall_ge_two {n k : ℕ} (ho : Odd n) (_hn : 7 ≤ n)
    (p : Die n → I) (t : Table n) {S Iset C : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (hS : S.card = 7)
    (hI : Iset ⊆ S) (hC : C ⊆ S) (hI2 : 2 ≤ Iset.card)
    (hII : ∀ i ∈ Iset, ∀ j ∈ Iset, ¬ Adj p i j)
    (hN : ∀ i ∈ Iset, ∀ j ∈ S, Adj p i j → j ∈ C) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w)
    (hgt : w < floorPay p t S k a) :
    Iset.card + 1 ≤ C.card := by
  by_contra! hle
  let C' : Finset (Fin n) := C \ Iset
  have hC'_sub : C' ⊆ S := Finset.sdiff_subset.trans hC
  have hdisj : Disjoint Iset C' := Finset.disjoint_sdiff
  have hC'_le : C'.card ≤ Iset.card := (Finset.card_le_card Finset.sdiff_subset).trans (by omega)
  have hN' : ∀ i ∈ Iset, ∀ j ∈ S, Adj p i j → j ∈ C' := fun i hi j hj hij =>
    Finset.mem_sdiff.mpr ⟨hN i hi j hj hij, fun hjI => hII i hi j hjI hij⟩
  have hhh : HallFree p S :=
    (odd_liveIn_ge_of_gt ho (by omega) p t hs (m' := 2) (by omega) rfl hw a hgt).1
  have hC'_ge : Iset.card ≤ C'.card := by
    by_contra! hlt
    exact hhh ⟨Iset, C', hI, hC'_sub, hdisj, hlt, hII, hN'⟩
  have hC'_eq : C'.card = Iset.card := le_antisymm hC'_le hC'_ge
  have hI_ne : Iset.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, hu⟩ := hall_eq_peel p t hI hI_ne hII hN' a
  let B := S \ (Iset ∪ C')
  have hIC_sub : Iset ∪ C' ⊆ S := Finset.union_subset hI hC'_sub
  have hIC_card : (Iset ∪ C').card = 2 * Iset.card := by
    rw [Finset.card_union_of_disjoint hdisj, hC'_eq]; omega
  have hB_card : B.card + 2 * Iset.card = S.card := by
    have := Finset.card_sdiff_add_card_eq_card hIC_sub
    dsimp only [B]; omega
  have hB_gt : w < floorPay p t B (k + Iset.card) u := hgt.trans_le hu
  have hB5 := witness_card_ge_five ho (by omega) p t (S := B) (k := k + Iset.card) (by omega) u hw hB_gt
  omega

/-- No `terminal` team `S` can have a live-disconnected component of size `2`. -/
theorem terminal_no_size_two_comp {n : ℕ} (p : Die n → I) (t : Table n)
    {S A B : Finset (Fin n)} (hterm : SignedPair.terminal p t S)
    (hAB : S = A ∪ B) (hdisj : Disjoint A B) (hsep : ∀ i ∈ A, ∀ j ∈ B, ¬ Adj p i j) :
    A.card ≠ 2 := by
  intro hA2
  obtain ⟨i, j, hij, hAeq⟩ := Finset.card_eq_two.mp hA2
  have hiA : i ∈ A := by rw [hAeq]; simp
  have hjA : j ∈ A := by rw [hAeq]; simp
  have hiB : i ∉ B := Finset.disjoint_left.mp hdisj hiA
  have hjB : j ∉ B := Finset.disjoint_left.mp hdisj hjA
  have hS_ins : S = insert i (insert j B) := by
    rw [hAB, hAeq, Finset.insert_union, Finset.singleton_union]
  obtain ⟨u, hu⟩ := even_comp_bound p t hdisj hsep (r := 1) (by decide) hA2
  have hpass : SignedPair.passes p t B i j := by
    rw [SignedPair.passes_iff p t hij hiB hjB]
    refine ⟨u, fun b => ?_⟩
    have h1 := hu b
    rw [pow_one, ← hAB, hS_ins] at h1
    exact h1
  exact hterm i j B hij hiB hjB hS_ins hpass

/-- **Connectedness of 7-player `terminal` witnesses** (all odd `n = 7 + 2k ≥ 7`, directly
strengthening upstream `R3.H2` at `|S| = 7`): every 7-player `terminal` witness beating `w_m`
is live-connected (no nontrivial live-disconnected partition `S = A ∪ B`). -/
theorem seven_terminal_connected {n k : ℕ} (ho : Odd n) (hn : 7 ≤ n)
    (p : Die n → I) (t : Table n) {S A B : Finset (Fin n)}
    (hterm : SignedPair.terminal p t S)
    (hs : n = S.card + 2 * k) (hS : S.card = 7)
    (hAB : S = A ∪ B) (hdisj : Disjoint A B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hsep : ∀ i ∈ A, ∀ j ∈ B, ¬ Adj p i j) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    floorPay p t S k a ≤ w := by
  by_contra! hgt
  have h7 : (A ∪ B).card = 7 := hAB ▸ hS
  have hsum : A.card + B.card = 7 := by rw [← Finset.card_union_of_disjoint hdisj, h7]
  have hAp : 0 < A.card := hAne.card_pos
  have hBp : 0 < B.card := hBne.card_pos
  rcases Nat.even_or_odd A.card with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h2 := (seven_even_comp_is_two ho hn p t hdisj hsep (r := r) (by omega) (by omega) h7
      (hAB ▸ hs) a hw (hAB ▸ hgt)).2.1
    exact terminal_no_size_two_comp p t hterm hAB hdisj hsep h2
  · have hBeven : B.card = 2 * (3 - r) := by omega
    have hsep' : ∀ i ∈ B, ∀ j ∈ A, ¬ Adj p i j := fun i hi j hj h => hsep j hj i hi h.symm
    have hAB' : S = B ∪ A := by rw [hAB, Finset.union_comm]
    have h2 := (seven_even_comp_is_two ho hn p t hdisj.symm hsep' (r := 3 - r) (by omega) hBeven
      (hAB' ▸ hS) (hAB' ▸ hs) a hw (hAB' ▸ hgt)).2.1
    exact terminal_no_size_two_comp p t hterm hAB' hdisj.symm hsep' h2

end

end OddConnected

namespace C7Core
open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel OddConnected
noncomputable section
private def IsC7 (p : Die 7 → I) : Prop :=
  ∃ e : Fin 7 → Fin 7, Function.Injective e ∧
    ∀ i j : Fin 7, Adj p (e i) (e j) ↔ (j = i + 1 ∨ i = j + 1)

/-- `C₃ + C₄` on `Fin 7`: disjoint 3-cycle `(e 0, e 1, e 2)` and 4-cycle `(e 3, e 4, e 5, e 6)`. -/
private def IsC3C4 (p : Die 7 → I) : Prop :=
  ∃ e : Fin 7 → Fin 7, Function.Injective e ∧
    ∀ i j : Fin 7, Adj p (e i) (e j) ↔
      (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 1 ∧ (j = 0 ∨ j = 2)) ∨ (i = 2 ∧ (j = 0 ∨ j = 1)) ∨
      (i = 3 ∧ (j = 4 ∨ j = 6)) ∨ (i = 4 ∧ (j = 3 ∨ j = 5)) ∨
      (i = 5 ∧ (j = 4 ∨ j = 6)) ∨ (i = 6 ∧ (j = 5 ∨ j = 3))

/-- Every 2-regular graph on `Fin 7` is either `C₇` or `C₃ + C₄`. -/
theorem seven_eq_seven_classify (p : Die 7 → I)
    (hdeg2 : ∀ i : Fin 7, (adjSet p Finset.univ i).card = 2) :
    IsC7 p ∨ IsC3C4 p := by
  have adj_iff_eq {x y z : Fin 7} (hxy : Adj p x y) (hxz : Adj p x z) (hyz : y ≠ z) :
      adjSet p Finset.univ x = {y, z} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset (mem_adjSet.mpr ⟨Finset.mem_univ _, hxy⟩)
        (Finset.singleton_subset_iff.mpr (mem_adjSet.mpr ⟨Finset.mem_univ _, hxz⟩)))
      (by rw [hdeg2 x, Finset.card_pair hyz])).symm
  have other_nbr {x y : Fin 7} (hxy : Adj p x y) :
      ∃ z : Fin 7, z ≠ x ∧ z ≠ y ∧ Adj p x z ∧ adjSet p Finset.univ x = {y, z} := by
    have hc : ((adjSet p Finset.univ x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem (mem_adjSet.mpr ⟨Finset.mem_univ _, hxy⟩), hdeg2 x]
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hc
    have hz_mem : z ∈ (adjSet p Finset.univ x).erase y := by rw [hz_eq]; simp
    obtain ⟨hzy, hza⟩ := Finset.mem_erase.mp hz_mem
    have hxz := (mem_adjSet.mp hza).2
    exact ⟨z, hxz.ne.symm, hzy, hxz, adj_iff_eq hxy hxz hzy.symm⟩
  -- Walk from `v0`: `v0 - v1 - v2 - ...`
  let v0 : Fin 7 := 0
  obtain ⟨v1, v6, hv16, hv0_eq⟩ := Finset.card_eq_two.mp (hdeg2 v0)
  have h01 : Adj p v0 v1 := (mem_adjSet.mp (by rw [hv0_eq]; simp : v1 ∈ adjSet p Finset.univ v0)).2
  have h06 : Adj p v0 v6 := (mem_adjSet.mp (by rw [hv0_eq]; simp : v6 ∈ adjSet p Finset.univ v0)).2
  obtain ⟨v2, hv21, hv20, h12, hv1_eq⟩ := other_nbr h01.symm
  by_cases hv26 : v2 = v6
  · -- Component `{v0, v1, v6}` is a `C₃`; remaining 4 vertices form a 2-regular graph, hence a `C₄`!
    right; subst v2
    have hv6_eq : adjSet p Finset.univ v6 = {v0, v1} := adj_iff_eq h06.symm h12.symm h01.ne
    let C : Finset (Fin 7) := {v0, v1, v6}
    have hC3 : C.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01.ne, h06.ne]), Finset.card_pair hv16]
    have hR4 : (Finset.univ \ C).card = 4 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C); simp [hC3] at this; exact this
    have hclosed {x y : Fin 7} (hx : x ∉ C) (hxy : Adj p x y) : y ∉ C := by
      intro hy; simp only [C, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hy' | hy' | hy'
      · have hm : x ∈ adjSet p Finset.univ v0 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hy' ▸ hxy).symm⟩
        rw [hv0_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hx (by rcases hm with h' | h' <;> simp [C, h'])
      · have hm : x ∈ adjSet p Finset.univ v1 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hy' ▸ hxy).symm⟩
        rw [hv1_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hx (by rcases hm with h' | h' <;> simp [C, h'])
      · have hm : x ∈ adjSet p Finset.univ v6 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hy' ▸ hxy).symm⟩
        rw [hv6_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hx (by rcases hm with h' | h' <;> simp [C, h'])
    obtain ⟨w0, hw0R⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ C).card)
    have hw0C := (Finset.mem_sdiff.mp hw0R).2
    obtain ⟨w1, w3, hw13, hw0_eq⟩ := Finset.card_eq_two.mp (hdeg2 w0)
    have ha01 : Adj p w0 w1 := (mem_adjSet.mp (by rw [hw0_eq]; simp : w1 ∈ adjSet p Finset.univ w0)).2
    have ha03 : Adj p w0 w3 := (mem_adjSet.mp (by rw [hw0_eq]; simp : w3 ∈ adjSet p Finset.univ w0)).2
    have hw1C : w1 ∉ C := hclosed hw0C ha01
    have hw3C : w3 ∉ C := hclosed hw0C ha03
    obtain ⟨w2, hw21, hw20, ha12, hw1_eq⟩ := other_nbr ha01.symm
    have hw2C : w2 ∉ C := hclosed hw1C ha12
    have hw23 : w2 ≠ w3 := by
      intro heq; subst w2
      have hT : ({w0, w1, w3} : Finset (Fin 7)) ⊆ Finset.univ \ C :=
        Finset.insert_subset hw0R (Finset.insert_subset (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw1C⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw3C⟩)))
      have hT3 : ({w0, w1, w3} : Finset (Fin 7)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [ha01.ne, ha03.ne]), Finset.card_pair hw13]
      have hrem : ((Finset.univ \ C) \ {w0, w1, w3}).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card hT; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ \ C) \ {w0, w1, w3}).card)
      obtain ⟨hzR, hzn⟩ := Finset.mem_sdiff.mp hz
      have hw3_eq := adj_iff_eq ha03.symm ha12.symm ha01.ne
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hdeg2 z]; decide : 0 < (adjSet p Finset.univ z).card)
      have hzu := (mem_adjSet.mp hu).2
      have huR : u ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hclosed (Finset.mem_sdiff.mp hzR).2 hzu⟩
      have hu_n : u ∉ ({w0, w1, w3} : Finset (Fin 7)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (hu' | hu' | hu')
        · have hm : z ∈ adjSet p Finset.univ w0 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hu' ▸ hzu).symm⟩
          rw [hw0_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hzn (by rcases hm with h' | h' <;> simp [h'])
        · have hm : z ∈ adjSet p Finset.univ w1 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hu' ▸ hzu).symm⟩
          rw [hw1_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hzn (by rcases hm with h' | h' <;> simp [h'])
        · have hm : z ∈ adjSet p Finset.univ w3 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hu' ▸ hzu).symm⟩
          rw [hw3_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hzn (by rcases hm with h' | h' <;> simp [h'])
      have : ({z, u} : Finset (Fin 7)) ⊆ (Finset.univ \ C) \ {w0, w1, w3} :=
        Finset.insert_subset hz (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨huR, hu_n⟩))
      have := Finset.card_le_card this; rw [Finset.card_pair hzu.ne, hrem] at this; omega
    obtain ⟨u, hu3, hu0, ha3u, hw3_eq⟩ := other_nbr ha03.symm
    have huC : u ∉ C := hclosed hw3C ha3u
    have hu2 : u = w2 := by
      have hsub : ({w0, w1, w2, w3} : Finset (Fin 7)) ⊆ Finset.univ \ C :=
        Finset.insert_subset hw0R (Finset.insert_subset (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw1C⟩)
          (Finset.insert_subset (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw2C⟩)
            (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw3C⟩))))
      have hc4 : ({w0, w1, w2, w3} : Finset (Fin 7)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [ha01.ne, hw20.symm, ha03.ne]),
            Finset.card_insert_of_notMem (by simp [hw21.symm, hw13]), Finset.card_pair hw23]
      have hEq : Finset.univ \ C = {w0, w1, w2, w3} := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have huR : u ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huC⟩
      rw [hEq] at huR; simp only [Finset.mem_insert, Finset.mem_singleton] at huR
      rcases huR with hu' | hu' | hu' | hu'
      · exact (hu0 hu').elim
      · have hm : w3 ∈ adjSet p Finset.univ w1 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hu' ▸ ha3u).symm⟩
        rw [hw1_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h' | h'
        · exact (ha03.ne h'.symm).elim
        · exact (hw23 h'.symm).elim
      · exact hu'
      · exact (hu3 hu').elim
    subst u
    have hw2_eq : adjSet p Finset.univ w2 = {w1, w3} := adj_iff_eq ha12.symm ha3u.symm hw13
    let e : Fin 7 → Fin 7 := ![v0, v1, v6, w0, w1, w2, w3]
    have hne_cw (x y : Fin 7) (hx : x ∈ C) (hy : y ∉ C) : x ≠ y := fun h => hy (h ▸ hx)
    have he_inj : Function.Injective e := by
      have hm0 : v0 ∈ C := by simp [C]
      have hm1 : v1 ∈ C := by simp [C]
      have hm6 : v6 ∈ C := by simp [C]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij
      all_goals first
        | rfl
        | exact False.elim (by first
            | exact hne_cw _ _ hm0 hw0C hij | exact hne_cw _ _ hm0 hw1C hij
            | exact hne_cw _ _ hm0 hw2C hij | exact hne_cw _ _ hm0 hw3C hij
            | exact hne_cw _ _ hm1 hw0C hij | exact hne_cw _ _ hm1 hw1C hij
            | exact hne_cw _ _ hm1 hw2C hij | exact hne_cw _ _ hm1 hw3C hij
            | exact hne_cw _ _ hm6 hw0C hij | exact hne_cw _ _ hm6 hw1C hij
            | exact hne_cw _ _ hm6 hw2C hij | exact hne_cw _ _ hm6 hw3C hij
            | exact hne_cw _ _ hm0 hw0C hij.symm | exact hne_cw _ _ hm0 hw1C hij.symm
            | exact hne_cw _ _ hm0 hw2C hij.symm | exact hne_cw _ _ hm0 hw3C hij.symm
            | exact hne_cw _ _ hm1 hw0C hij.symm | exact hne_cw _ _ hm1 hw1C hij.symm
            | exact hne_cw _ _ hm1 hw2C hij.symm | exact hne_cw _ _ hm1 hw3C hij.symm
            | exact hne_cw _ _ hm6 hw0C hij.symm | exact hne_cw _ _ hm6 hw1C hij.symm
            | exact hne_cw _ _ hm6 hw2C hij.symm | exact hne_cw _ _ hm6 hw3C hij.symm
            | exact h01.ne hij | exact h01.ne.symm hij | exact h06.ne hij | exact h06.ne.symm hij
            | exact hv16 hij | exact hv16.symm hij
            | exact ha01.ne hij | exact ha01.ne.symm hij | exact ha03.ne hij | exact ha03.ne.symm hij
            | exact hw20 hij | exact hw20.symm hij | exact hw21 hij | exact hw21.symm hij
            | exact hw13 hij | exact hw13.symm hij | exact hw23 hij | exact hw23.symm hij)
    refine ⟨e, he_inj, fun i j => ?_⟩
    have hiff : Adj p (e i) (e j) ↔ e j ∈ adjSet p Finset.univ (e i) := by
      rw [mem_adjSet]; exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, And.right⟩
    rw [hiff]
    have hadj_e (i : Fin 7) : adjSet p Finset.univ (e i) =
        match i with
        | 0 => {e 1, e 2} | 1 => {e 0, e 2} | 2 => {e 0, e 1}
        | 3 => {e 4, e 6} | 4 => {e 3, e 5} | 5 => {e 4, e 6} | 6 => {e 3, e 5} := by
      fin_cases i
      · exact hv0_eq
      · exact hv1_eq
      · exact hv6_eq
      · exact hw0_eq
      · exact hw1_eq
      · exact hw2_eq
      · exact hw3_eq
    rw [hadj_e i]
    fin_cases i <;> fin_cases j <;> simp only [Finset.mem_insert, Finset.mem_singleton, he_inj.eq_iff] <;> decide
  · -- `v2 ≠ v6`: walk to `v3`, check `v3 = v6` (→ `C₄ + C₃`) or else `v4, v5` (→ `C₇`)!
    obtain ⟨v3, hv32, hv31, h23, hv2_eq⟩ := other_nbr h12.symm
    have hv30 : v3 ≠ v0 := fun h => by
      have hm : v2 ∈ adjSet p Finset.univ v0 := mem_adjSet.mpr ⟨Finset.mem_univ _, (h ▸ h23).symm⟩
      rw [hv0_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h'
      · exact hv21 h'
      · exact hv26 h'
    by_cases hv36 : v3 = v6
    · -- Component `{v0, v1, v2, v6}` is a `C₄`; remaining 3 vertices form a `C₃`!
      right; subst v3
      have hv6_eq : adjSet p Finset.univ v6 = {v0, v2} := adj_iff_eq h06.symm h23.symm hv20.symm
      let Q : Finset (Fin 7) := {v0, v1, v2, v6}
      have hQ4 : Q.card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [h01.ne, hv20.symm, h06.ne]),
            Finset.card_insert_of_notMem (by simp [hv21.symm, hv16]), Finset.card_pair hv26]
      have hR3 : (Finset.univ \ Q).card = 3 := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Q); simp [hQ4] at this; exact this
      obtain ⟨a, b, c, hab, hac, hbc, hReq⟩ := Finset.card_eq_three.mp hR3
      have hclosed {x y : Fin 7} (hx : x ∉ Q) (hxy : Adj p x y) : y ∉ Q := by
        intro hy; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with hy' | hy' | hy' | hy'
        · have hm : x ∈ adjSet p Finset.univ v0 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hy' ▸ hxy).symm⟩
          rw [hv0_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hx (by rcases hm with h' | h' <;> simp [Q, h'])
        · have hm : x ∈ adjSet p Finset.univ v1 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hy' ▸ hxy).symm⟩
          rw [hv1_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hx (by rcases hm with h' | h' <;> simp [Q, h'])
        · have hm : x ∈ adjSet p Finset.univ v2 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hy' ▸ hxy).symm⟩
          rw [hv2_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hx (by rcases hm with h' | h' <;> simp [Q, h'])
        · have hm : x ∈ adjSet p Finset.univ v6 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hy' ▸ hxy).symm⟩
          rw [hv6_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hx (by rcases hm with h' | h' <;> simp [Q, h'])
      have hsub_R (x : Fin 7) (hx : x ∈ Finset.univ \ Q) : adjSet p Finset.univ x = (Finset.univ \ Q).erase x :=
        Finset.eq_of_subset_of_card_le
          (fun y hy => Finset.mem_erase.mpr ⟨(mem_adjSet.mp hy).2.ne.symm,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hclosed (Finset.mem_sdiff.mp hx).2 (mem_adjSet.mp hy).2⟩⟩)
          (by rw [Finset.card_erase_of_mem hx, hR3, hdeg2 x])
      have haR : a ∈ Finset.univ \ Q := by rw [hReq]; simp
      have hbR : b ∈ Finset.univ \ Q := by rw [hReq]; simp
      have hcR : c ∈ Finset.univ \ Q := by rw [hReq]; simp
      have ha_eq : adjSet p Finset.univ a = {b, c} := by
        rw [hsub_R a haR, hReq, Finset.erase_insert (by simp [hab, hac])]
      have hb_eq : adjSet p Finset.univ b = {a, c} := by
        rw [hsub_R b hbR, hReq, Finset.insert_comm a b, Finset.erase_insert (by simp [hab.symm, hbc])]
      have hc_eq : adjSet p Finset.univ c = {a, b} := by
        rw [hsub_R c hcR, hReq]
        ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxc, rfl | rfl | rfl⟩
          · exact .inl rfl
          · exact .inr rfl
          · exact (hxc rfl).elim
        · rintro (rfl | rfl)
          · exact ⟨hac, .inl rfl⟩
          · exact ⟨hbc, .inr (.inl rfl)⟩
      let e : Fin 7 → Fin 7 := ![a, b, c, v0, v1, v2, v6]
      have hne_qr (x y : Fin 7) (hx : x ∈ Q) (hy : y ∉ Q) : x ≠ y := fun h => hy (h ▸ hx)
      have haQ := (Finset.mem_sdiff.mp haR).2
      have hbQ := (Finset.mem_sdiff.mp hbR).2
      have hcQ := (Finset.mem_sdiff.mp hcR).2
      have he_inj : Function.Injective e := by
        have hm0 : v0 ∈ Q := by simp [Q]
        have hm1 : v1 ∈ Q := by simp [Q]
        have hm2 : v2 ∈ Q := by simp [Q]
        have hm6 : v6 ∈ Q := by simp [Q]
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij
        all_goals first
          | rfl
          | exact False.elim (by first
              | exact hne_qr _ _ hm0 haQ hij | exact hne_qr _ _ hm0 hbQ hij | exact hne_qr _ _ hm0 hcQ hij
              | exact hne_qr _ _ hm1 haQ hij | exact hne_qr _ _ hm1 hbQ hij | exact hne_qr _ _ hm1 hcQ hij
              | exact hne_qr _ _ hm2 haQ hij | exact hne_qr _ _ hm2 hbQ hij | exact hne_qr _ _ hm2 hcQ hij
              | exact hne_qr _ _ hm6 haQ hij | exact hne_qr _ _ hm6 hbQ hij | exact hne_qr _ _ hm6 hcQ hij
              | exact hne_qr _ _ hm0 haQ hij.symm | exact hne_qr _ _ hm0 hbQ hij.symm | exact hne_qr _ _ hm0 hcQ hij.symm
              | exact hne_qr _ _ hm1 haQ hij.symm | exact hne_qr _ _ hm1 hbQ hij.symm | exact hne_qr _ _ hm1 hcQ hij.symm
              | exact hne_qr _ _ hm2 haQ hij.symm | exact hne_qr _ _ hm2 hbQ hij.symm | exact hne_qr _ _ hm2 hcQ hij.symm
              | exact hne_qr _ _ hm6 haQ hij.symm | exact hne_qr _ _ hm6 hbQ hij.symm | exact hne_qr _ _ hm6 hcQ hij.symm
              | exact hab hij | exact hab.symm hij | exact hac hij | exact hac.symm hij | exact hbc hij | exact hbc.symm hij
              | exact h01.ne hij | exact h01.ne.symm hij | exact hv20 hij | exact hv20.symm hij
              | exact h06.ne hij | exact h06.ne.symm hij | exact hv21 hij | exact hv21.symm hij
              | exact hv16 hij | exact hv16.symm hij | exact hv26 hij | exact Ne.symm hv26 hij)
      refine ⟨e, he_inj, fun i j => ?_⟩
      have hiff : Adj p (e i) (e j) ↔ e j ∈ adjSet p Finset.univ (e i) := by
        rw [mem_adjSet]; exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, And.right⟩
      rw [hiff]
      have hadj_e (i : Fin 7) : adjSet p Finset.univ (e i) =
          match i with
          | 0 => {e 1, e 2} | 1 => {e 0, e 2} | 2 => {e 0, e 1}
          | 3 => {e 4, e 6} | 4 => {e 3, e 5} | 5 => {e 4, e 6} | 6 => {e 3, e 5} := by
        fin_cases i
        · exact ha_eq
        · exact hb_eq
        · exact hc_eq
        · exact hv0_eq
        · exact hv1_eq
        · exact hv2_eq
        · exact hv6_eq
      rw [hadj_e i]
      fin_cases i <;> fin_cases j <;> simp only [Finset.mem_insert, Finset.mem_singleton, he_inj.eq_iff] <;> decide
    · -- `v3 ≠ v6`: walk backwards from `v6` to `v5`!
      obtain ⟨v5, hv56, hv50, h56, hv6_eq⟩ := other_nbr h06.symm
      have hv51 : v5 ≠ v1 := fun h => by
        have hm : v6 ∈ adjSet p Finset.univ v1 := mem_adjSet.mpr ⟨Finset.mem_univ _, (h ▸ h56).symm⟩
        rw [hv1_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h' | h'
        · exact h06.ne h'.symm
        · exact hv26 h'.symm
      have hv52 : v5 ≠ v2 := fun h => by
        have hm : v6 ∈ adjSet p Finset.univ v2 := mem_adjSet.mpr ⟨Finset.mem_univ _, (h ▸ h56).symm⟩
        rw [hv2_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h' | h'
        · exact hv16 h'.symm
        · exact hv36 h'.symm
      by_cases hv53 : v5 = v3
      · -- Component `{v0, v1, v2, v3, v6}` is a `C₅`; remaining 2 vertices can't be 2-regular! Contradiction!
        subst v5
        have hP5 : ({v0, v1, v2, v3, v6} : Finset (Fin 7)).card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp [h01.ne, hv20.symm, hv30.symm, h06.ne]),
              Finset.card_insert_of_notMem (by simp [hv21.symm, hv31.symm, hv16]),
              Finset.card_insert_of_notMem (by simp [hv32.symm, hv26]), Finset.card_pair hv36]
        have hR2 : (Finset.univ \ {v0, v1, v2, v3, v6}).card = 2 := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ {v0, v1, v2, v3, v6}); simp [hP5] at this; exact this
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ {v0, v1, v2, v3, v6}).card)
        have hxn := (Finset.mem_sdiff.mp hx).2
        have hv3_eq := adj_iff_eq h23.symm h56.symm hv26
        have hsub : adjSet p Finset.univ x ⊆ (Finset.univ \ {v0, v1, v2, v3, v6}).erase x := by
          intro y hy
          have hxy := (mem_adjSet.mp hy).2
          refine Finset.mem_erase.mpr ⟨hxy.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (hy' | hy' | hy' | hy' | hy')
          · have hm : x ∈ adjSet p Finset.univ v0 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hy' ▸ hxy).symm⟩
            rw [hv0_eq] at hm; exact hxn (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with h' | h' <;> simp [h'])
          · have hm : x ∈ adjSet p Finset.univ v1 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hy' ▸ hxy).symm⟩
            rw [hv1_eq] at hm; exact hxn (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with h' | h' <;> simp [h'])
          · have hm : x ∈ adjSet p Finset.univ v2 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hy' ▸ hxy).symm⟩
            rw [hv2_eq] at hm; exact hxn (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with h' | h' <;> simp [h'])
          · have hm : x ∈ adjSet p Finset.univ v3 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hy' ▸ hxy).symm⟩
            rw [hv3_eq] at hm; exact hxn (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with h' | h' <;> simp [h'])
          · have hm : x ∈ adjSet p Finset.univ v6 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hy' ▸ hxy).symm⟩
            rw [hv6_eq] at hm; exact hxn (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with h' | h' <;> simp [h'])
        have := Finset.card_le_card hsub; rw [hdeg2 x, Finset.card_erase_of_mem hx, hR2] at this; omega
      · -- Exactly 6 distinct vertices `{v0, v1, v2, v3, v5, v6}`! Let `v4` be the unique 7th vertex!
        left
        let P : Finset (Fin 7) := {v0, v1, v2, v3, v5, v6}
        have hP6 : P.card = 6 := by
          rw [Finset.card_insert_of_notMem (by simp [h01.ne, hv20.symm, hv30.symm, hv50.symm, h06.ne]),
              Finset.card_insert_of_notMem (by simp [hv21.symm, hv31.symm, hv51.symm, hv16]),
              Finset.card_insert_of_notMem (by simp [hv32.symm, hv52.symm, hv26]),
              Finset.card_insert_of_notMem (by simp [Ne.symm hv53, hv36]),
              Finset.card_pair hv56]
        have hR1 : (Finset.univ \ P).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ P); simp [hP6] at this; exact this
        obtain ⟨v4, hv4_eq⟩ := Finset.card_eq_one.mp hR1
        have hv4P : v4 ∉ P := (Finset.mem_sdiff.mp (by rw [hv4_eq]; simp : v4 ∈ Finset.univ \ P)).2
        have hv40 : v4 ≠ v0 := fun h => hv4P (by simp [P, h])
        have hv41 : v4 ≠ v1 := fun h => hv4P (by simp [P, h])
        have hv42 : v4 ≠ v2 := fun h => hv4P (by simp [P, h])
        have hv43 : v4 ≠ v3 := fun h => hv4P (by simp [P, h])
        have hv45 : v4 ≠ v5 := fun h => hv4P (by simp [P, h])
        have hv46 : v4 ≠ v6 := fun h => hv4P (by simp [P, h])
        have hnbr_v4 (x : Fin 7) (hx : Adj p v4 x) : x = v3 ∨ x = v5 := by
          have hxP : x ∈ P := by
            by_contra hnot
            have hm : x ∈ Finset.univ \ P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
            rw [hv4_eq, Finset.mem_singleton] at hm; exact hx.ne hm.symm
          simp only [P, Finset.mem_insert, Finset.mem_singleton] at hxP
          rcases hxP with hx' | hx' | hx' | hx' | hx' | hx'
          · have hm : v4 ∈ adjSet p Finset.univ v0 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hx' ▸ hx).symm⟩
            rw [hv0_eq] at hm; simp [hv41, hv46] at hm
          · have hm : v4 ∈ adjSet p Finset.univ v1 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hx' ▸ hx).symm⟩
            rw [hv1_eq] at hm; simp [hv40, hv42] at hm
          · have hm : v4 ∈ adjSet p Finset.univ v2 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hx' ▸ hx).symm⟩
            rw [hv2_eq] at hm; simp [hv41, hv43] at hm
          · exact .inl hx'
          · exact .inr hx'
          · have hm : v4 ∈ adjSet p Finset.univ v6 := mem_adjSet.mpr ⟨Finset.mem_univ _, (hx' ▸ hx).symm⟩
            rw [hv6_eq] at hm; simp [hv40, hv45] at hm
        have hv4_nbr : adjSet p Finset.univ v4 = {v3, v5} :=
          Finset.eq_of_subset_of_card_le
            (fun x hx => by rcases hnbr_v4 x (mem_adjSet.mp hx).2 with rfl | rfl <;> simp)
            (by rw [Finset.card_pair (Ne.symm hv53), hdeg2 v4])
        have h34 : Adj p v3 v4 := (mem_adjSet.mp (by rw [hv4_nbr]; simp : v3 ∈ adjSet p Finset.univ v4)).2.symm
        have h45 : Adj p v4 v5 := (mem_adjSet.mp (by rw [hv4_nbr]; simp : v5 ∈ adjSet p Finset.univ v4)).2
        have hv3_eq : adjSet p Finset.univ v3 = {v2, v4} := adj_iff_eq h23.symm h34 hv42.symm
        have hv5_eq : adjSet p Finset.univ v5 = {v4, v6} := adj_iff_eq h45.symm h56.symm hv46
        let e : Fin 7 → Fin 7 := fun i => match i with
          | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | 5 => v5 | 6 => v6
        have hlt_ne (i j : Fin 7) (h : i < j) : e i ≠ e j := by
          fin_cases i <;> fin_cases j <;> try (exfalso; revert h; decide)
          · exact h01.ne
          · exact hv20.symm
          · exact hv30.symm
          · exact hv40.symm
          · exact hv50.symm
          · exact h06.ne
          · exact hv21.symm
          · exact hv31.symm
          · exact hv41.symm
          · exact hv51.symm
          · exact hv16
          · exact hv32.symm
          · exact hv42.symm
          · exact hv52.symm
          · exact hv26
          · exact hv43.symm
          · exact Ne.symm hv53
          · exact hv36
          · exact hv45
          · exact hv46
          · exact hv56
        have he_inj : Function.Injective e := fun i j hij => by
          rcases lt_trichotomy i j with h | rfl | h
          · exact (hlt_ne i j h hij).elim
          · rfl
          · exact (hlt_ne j i h hij.symm).elim
        refine ⟨e, he_inj, fun i j => ?_⟩
        have hiff : Adj p (e i) (e j) ↔ e j ∈ adjSet p Finset.univ (e i) := by
          rw [mem_adjSet]; exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, And.right⟩
        rw [hiff]
        have hadj_e (i : Fin 7) : adjSet p Finset.univ (e i) =
            match i with
            | 0 => {e 1, e 6} | 1 => {e 0, e 2} | 2 => {e 1, e 3}
            | 3 => {e 2, e 4} | 4 => {e 3, e 5} | 5 => {e 4, e 6} | 6 => {e 0, e 5} := by
          fin_cases i
          · exact hv0_eq
          · exact hv1_eq
          · exact hv2_eq
          · exact hv3_eq
          · exact hv4_nbr
          · exact hv5_eq
          · exact hv6_eq
        rw [hadj_e i]
        fin_cases i <;> fin_cases j <;> simp only [Finset.mem_insert, Finset.mem_singleton, he_inj.eq_iff] <;> decide

private lemma pin_eq_ite {n : ℕ} (p : Die n → I) (d : Die n) (b : Bool) (x : Die n) :
    pin p d b x = if x = d then (if b then 1 else 0) else p x := by
  by_cases h : x = d
  · subst x; cases b <;> simp [pin]
  · rw [if_neg h]; exact Function.update_of_ne h _ _

private lemma avg_eq_sum_over_edges {n : ℕ} (E : Finset (Die n)) :
    ∀ (p : Die n → I) (f : Outcome n → ℝ),
      avg p f = ∑ b : E → Bool, (∏ d : E, prob (p d.1) (b d)) *
        avg (fun d => if h : d ∈ E then (if b ⟨d, h⟩ then 1 else 0) else p d) f := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    intro p f
    simp only [Finset.notMem_empty, ↓reduceDIte]
    have huniq : ∀ b : (∅ : Finset (Die n)) → Bool, b = fun x => (Finset.notMem_empty x.1 x.2).elim :=
      fun b => funext fun x => (Finset.notMem_empty x.1 x.2).elim
    rw [Fintype.sum_eq_single (fun x => (Finset.notMem_empty x.1 x.2).elim) (fun b hb => (hb (huniq b)).elim)]
    simp
  | @insert d0 E' hd0 ih =>
    intro p f
    rw [avg_split p d0 f, ih (pin p d0 false) f, ih (pin p d0 true) f]
    let eB : (Bool × (E' → Bool)) ≃ (↥(insert d0 E') → Bool) :=
      { toFun := fun ⟨b0, b'⟩ x =>
          if h : x.1 = d0 then b0
          else b' ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
        invFun := fun b => (b ⟨d0, Finset.mem_insert_self d0 E'⟩,
          fun x => b ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
        left_inv := fun ⟨b0, b'⟩ => by
          apply Prod.ext
          · simp
          · funext ⟨x, hx⟩; have hne : x ≠ d0 := fun h => hd0 (h ▸ hx); simp [hne]
        right_inv := fun b => funext fun ⟨x, hx⟩ => by
          dsimp only; split_ifs with h
          · subst x; rfl
          · rfl }
    rw [← Equiv.sum_comp eB, Fintype.sum_prod_type, Fintype.sum_bool]
    have hside (b0 : Bool) :
        prob (p d0) b0 * ∑ b' : E' → Bool, (∏ d : E', prob (pin p d0 b0 d.1) (b' d)) *
          avg (fun d => if h : d ∈ E' then (if b' ⟨d, h⟩ then 1 else 0) else pin p d0 b0 d) f =
        ∑ b' : E' → Bool, (∏ d : ↥(insert d0 E'), prob (p d.1) (eB (b0, b') d)) *
          avg (fun d => if h : d ∈ insert d0 E' then (if eB (b0, b') ⟨d, h⟩ then 1 else 0) else p d) f := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b' _
      have hprod : ∏ d : ↥(insert d0 E'), prob (p d.1) (eB (b0, b') d) =
          prob (p d0) b0 * ∏ d : E', prob (pin p d0 b0 d.1) (b' d) := by
        let eOpt : Option E' ≃ ↥(insert d0 E') :=
          { toFun := fun o => match o with
              | none => ⟨d0, Finset.mem_insert_self d0 E'⟩
              | some x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
            invFun := fun d => if h : d.1 = d0 then none else some ⟨d.1, (Finset.mem_insert.mp d.2).resolve_left h⟩
            left_inv := fun o => by
              cases o with
              | none => simp
              | some x =>
                have hne : x.1 ≠ d0 := fun h => hd0 (h ▸ x.2)
                simp [hne]
            right_inv := fun ⟨d, hd⟩ => by
              by_cases h : d = d0
              · subst d; simp
              · simp [h] }
        rw [← Equiv.prod_comp eOpt, Fintype.prod_option]
        congr 1
        · dsimp only [eOpt, eB]; simp
        · apply Finset.prod_congr rfl; intro ⟨d, hd⟩ _
          have hne : d ≠ d0 := fun h => hd0 (h ▸ hd)
          dsimp only [eOpt, eB]; simp [pin, hne]
      have hfn : (fun d => if h : d ∈ E' then (if b' ⟨d, h⟩ then (1 : I) else 0) else pin p d0 b0 d) =
          (fun d => if h : d ∈ insert d0 E' then (if eB (b0, b') ⟨d, h⟩ then (1 : I) else 0) else p d) := by
        funext d
        by_cases h1 : d = d0
        · subst d; simp [hd0, eB, pin_eq_ite]
        · by_cases h2 : d ∈ E'
          · simp [h1, h2, eB]
          · simp [h1, h2, pin]
      rw [hprod, hfn]; ring
    have hfl : (1 - (p d0 : ℝ)) = prob (p d0) false := by simp [prob]
    have htr : (p d0 : ℝ) = prob (p d0) true := by simp [prob]
    rw [hfl, htr, hside false, hside true]; ring

private lemma avg_unanimous_indep {n : ℕ} (q : Die n → I) (t : Table n) (S : Finset (Fin n)) (bl : Bool)
    (hindep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ Adj q i j) :
    avg q (unanimous t S bl) = ∏ i ∈ S, avg q (fun w => face bl (t i fun d => w d.val)) := by
  classical
  induction S using Finset.induction_on with
  | empty => unfold unanimous; simp [avg_one]
  | @insert i0 R hi0 ih =>
    have hEq : unanimous t (insert i0 R) bl =
        fun w => (∏ i ∈ ({i0} : Finset (Fin n)), face bl (t i fun d => w d.val)) *
          (∏ r ∈ R, face bl (t r fun d => w d.val)) := by
      funext w; unfold unanimous; rw [Finset.prod_insert hi0, Finset.prod_singleton]
    rw [hEq, indep_avg q (Finset.disjoint_singleton_left.mpr hi0)
      (fun i hi j hj hadj => by
        simp only [Finset.mem_singleton] at hi hj; exact hadj.ne (hi.trans hj.symm))
      (fun i hi r hr hadj => by
        simp only [Finset.mem_singleton] at hi; subst i
        exact hindep i0 (Finset.mem_insert_self _ _) r (Finset.mem_insert_of_mem hr)
          (fun h => hi0 (h ▸ hr)) hadj)
      (fun i w => face bl (t i fun d => w d.val))
      (fun i _ z u hz => congrArg (face bl) (congrArg (t i) (funext fun d => hz d.val ⟨i, Finset.mem_singleton_self _, d.property⟩)))
      (fun z u hz => Finset.prod_congr rfl fun r hr =>
        congrArg (face bl) (congrArg (t r) (funext fun d => hz d.val ⟨r, hr, d.property⟩)))]
    rw [Finset.prod_singleton, Finset.prod_insert hi0]
    congr 1
    exact ih (fun i hi j hj hne => hindep i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne)

private lemma avg_face_eq {n : ℕ} (q : Die n → I) (t : Table n) (i : Fin n) (bl : Bool)
    (hbd : avg q (fun w => (t i fun d => w d.val : ℝ)) ∈ Set.Icc (0 : ℝ) 1) :
    avg q (fun w => face bl (t i fun d => w d.val)) =
      face bl (⟨avg q (fun w => (t i fun d => w d.val : ℝ)), hbd⟩ : I) := by
  cases bl
  · simp only [face, Bool.false_eq_true, ↓reduceIte]
    unfold avg; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    have h1 : ∑ z, mass q z = 1 := by simpa [avg] using avg_one q
    rw [h1]
  · simp [face]

private lemma avg_agree_on_reads {n : ℕ} {A : Finset (Fin n)} {g : Outcome n → ℝ}
    (hg : ReadsSet A g) {p q : Die n → I}
    (heq : ∀ d : Die n, (∃ i ∈ A, i ∈ d.val) → p d = q d) :
    avg p g = avg q g := by
  classical
  have haux : ∀ (D : Finset (Die n)) (p' : Die n → I),
      (∀ d ∈ D, (∀ i ∈ A, i ∉ d.val)) →
      avg (fun d => if d ∈ D then q d else p' d) g = avg p' g := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro p' _; simp
    | @insert d0 D' hd0 ih =>
      intro p' hdisj
      let p1 : Die n → I := fun d => if d ∈ insert d0 D' then q d else p' d
      let p2 : Die n → I := fun d => if d ∈ D' then q d else p' d
      have hds : Disjoint A d0.val := Finset.disjoint_left.mpr (hdisj d0 (Finset.mem_insert_self _ _))
      have hsplit1 := avg_split p1 d0 g
      have hsplit2 := avg_split p2 d0 g
      rw [reads_pin_avg hg p1 hds false, reads_pin_avg hg p1 hds true] at hsplit1
      rw [reads_pin_avg hg p2 hds false, reads_pin_avg hg p2 hds true] at hsplit2
      have he1 : avg p1 g = avg p2 g := by
        have hpeq : pin p1 d0 false = pin p2 d0 false := funext fun d => by
          by_cases h : d = d0
          · subst d; simp [pin]
          · simp [pin, p1, p2, h]
        have hpeq' : avg p1 g = avg (pin p1 d0 false) g := (reads_pin_avg hg p1 hds false).symm
        have hpeq'' : avg p2 g = avg (pin p2 d0 false) g := (reads_pin_avg hg p2 hds false).symm
        rw [hpeq', hpeq, ← hpeq'']
      exact he1.trans (ih p' (fun d hd => hdisj d (Finset.mem_insert_of_mem hd)))
  let D : Finset (Die n) := Finset.univ.filter fun d => ∀ i ∈ A, i ∉ d.val
  have h1 := haux D p (fun d hd => (Finset.mem_filter.mp hd).2)
  have hpe : (fun d => if d ∈ D then q d else p d) = q := funext fun d => by
    by_cases hd : d ∈ D
    · simp [hd]
    · simp only [hd, ↓reduceIte]
      have h := (Finset.mem_filter.not.mp hd)
      simp only [Finset.mem_univ, true_and] at h
      push Not at h
      exact heq d h
  rw [hpe] at h1
  exact h1.symm

set_option maxHeartbeats 600000 in
/-- General-`m` binary reduction on any covering edge set `E : Finset (Die m)`. -/
lemma reduce_to_binK {n m : ℕ} (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (v : Fin m → Fin n) (hv_inj : Function.Injective v) (hSeq : S = Finset.univ.image v)
    (E : Finset (Die m)) (hcovE : BinaryReduction.Sparse.Covers E)
    (hcov : ∀ d ∈ liveIn p S, ∃ dm ∈ E, dm.val.image v = d.val) :
    ∃ (q : Die m → I) (tm : Table m), Admissible tm ∧ live q ⊆ E ∧
      col p t S true ≤ headPoly q tm ∧ col p t S false ≤ tailPoly q tm := by
  classical
  let dieV (d : Die m) : Die n :=
    ⟨d.val.image v, by rw [Finset.card_image_of_injective _ hv_inj, d.property]⟩
  have hdieV_inj : Function.Injective dieV := fun d e h =>
    Subtype.ext (Finset.image_injective hv_inj (congrArg Subtype.val h))
  let pm : Die m → I := fun d => p (dieV d)
  let En : Finset (Die n) := E.image dieV
  let pfix (b : Outcome m) : Die n → I := fun d =>
    if h : ∃ dm ∈ E, dieV dm = d then (if b h.choose then 1 else 0) else p d
  let F : Local m := fun i b => avg (pfix b) (fun w => (t (v i) fun d => w d.val : ℝ))
  have hF_bd (i : Fin m) (b : Outcome m) : F i b ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨avg_nonneg (fun w => (t (v i) _).property.1) _, ?_⟩
    have hle : F i b ≤ avg (pfix b) (fun _ => 1) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (t (v i) _).property.2 (mass_good _ w)
    rwa [avg_one] at hle
  have hF_valid : Valid F := by
    refine ⟨hF_bd, fun i b b' hbb' => ?_⟩
    refine avg_agree_on_reads (A := {v i})
      (fun z u hz => congrArg (fun x : I => (x : ℝ)) (congrArg (t (v i)) (funext fun d =>
        hz d.val ⟨v i, Finset.mem_singleton_self _, d.property⟩))) ?_
    intro d ⟨x, hx, hxd⟩
    simp only [Finset.mem_singleton] at hx; subst x
    by_cases h : ∃ dm ∈ E, dieV dm = d
    · simp only [pfix, h, ↓reduceDIte]
      obtain ⟨_, hdeq⟩ := Exists.choose_spec h
      have hmem : v i ∈ (dieV h.choose).val := congrArg Subtype.val hdeq ▸ hxd
      obtain ⟨j, hj, hjv⟩ := Finset.mem_image.mp hmem
      have := hv_inj hjv; subst j
      rw [hbb' h.choose hj]
    · simp only [pfix, h, ↓reduceDIte]
  have hF_onE : ∀ i b b', (∀ d ∈ E, b d = b' d) → F i b = F i b' := by
    intro i b b' hE
    have hp_eq : pfix b = pfix b' := funext fun d => by
      by_cases h : ∃ dm ∈ E, dieV dm = d
      · simp only [pfix, h, ↓reduceDIte, hE h.choose (Exists.choose_spec h).1]
      · simp only [pfix, h, ↓reduceDIte]
    simp [F, hp_eq]
  have hF_on : ∀ i b b', (∀ d ∈ E, b d = b' d) → (∀ d ∉ live pm, b d = b' d) → F i b = F i b' :=
    fun i b b' hE _ => hF_onE i b b' hE
  obtain ⟨q, tm, htm, hlive, hH, hT⟩ :=
    BinaryReduction.Sparse.binary pm hF_valid hcovE hF_on
  have hcol_eq (bl : Bool) : col p t S bl =
      avg pm (fun b => ∏ i : Fin m, face bl (⟨F i b, hF_bd i b⟩ : I)) := by
    have hind (b : Outcome m) :
        ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ Adj (pfix b) i j := by
      intro i hi j hj hij ⟨d, hd_live, hid, hjd, _⟩
      have hd_sub : d.val ⊆ S := by
        have hde := die_pair_eq hid hjd hij
        intro x hx; rw [hde] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hd_in_p : d ∈ live p := by
        by_cases h : ∃ dm ∈ E, dieV dm = d
        · dsimp only [pfix] at hd_live; rw [mem_live, dif_pos h] at hd_live
          cases hbh : b h.choose <;> simp [hbh] at hd_live
        · dsimp only [pfix] at hd_live; rw [mem_live, dif_neg h] at hd_live; exact mem_live.mpr hd_live
      obtain ⟨dm, hdmE, hdm_eq⟩ := hcov d (Finset.mem_filter.mpr ⟨hd_in_p, hd_sub⟩)
      have hex : ∃ dm ∈ E, dieV dm = d := ⟨dm, hdmE, Subtype.ext hdm_eq⟩
      rw [mem_live] at hd_live; dsimp only [pfix] at hd_live; rw [dif_pos hex] at hd_live
      cases hbh : b hex.choose <;> simp [hbh] at hd_live
    have hprod_eq (b : Outcome m) :
        avg (pfix b) (unanimous t S bl) =
        ∏ i : Fin m, face bl (⟨F i b, hF_bd i b⟩ : I) := by
      rw [avg_unanimous_indep (pfix b) t S bl (hind b), hSeq,
          Finset.prod_image (fun _ _ _ _ h => hv_inj h)]
      apply Finset.prod_congr rfl; intro i _
      exact avg_face_eq (pfix b) t (v i) bl (hF_bd i b)
    have hstep1 := avg_eq_sum_over_edges En p (unanimous t S bl)
    let eEn : E ≃ En :=
      { toFun := fun dm => ⟨dieV dm.1, Finset.mem_image_of_mem dieV dm.2⟩
        invFun := fun d => ⟨(Finset.mem_image.mp d.2).choose, (Finset.mem_image.mp d.2).choose_spec.1⟩
        left_inv := fun dm => Subtype.ext (hdieV_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem dieV dm.2)).choose_spec.2))
        right_inv := fun d => Subtype.ext ((Finset.mem_image.mp d.2).choose_spec.2) }
    let extB (b : E → Bool) : Outcome m := fun dm => if h : dm ∈ E then b ⟨dm, h⟩ else false
    have hstep2 : avg pm (fun b => ∏ i : Fin m, face bl (⟨F i b, hF_bd i b⟩ : I)) =
        ∑ b : E → Bool, (∏ dm : E, prob (pm dm.1) (b dm)) *
          ∏ i : Fin m, face bl (⟨F i (extB b), hF_bd i (extB b)⟩ : I) := by
      have h := avg_eq_sum_over_edges E pm (fun b => ∏ i : Fin m, face bl (⟨F i b, hF_bd i b⟩ : I))
      rw [h]
      apply Finset.sum_congr rfl; intro b _
      refine congrArg₂ (· * ·) rfl ?_
      let pmB : Die m → I := fun d => if h : d ∈ E then (if b ⟨d, h⟩ then 1 else 0) else pm d
      have hpure : avg pmB (fun b' => ∏ i : Fin m, face bl (⟨F i b', hF_bd i b'⟩ : I)) =
          ∏ i : Fin m, face bl (⟨F i (extB b), hF_bd i (extB b)⟩ : I) := by
        have hconst : ∀ b' : Outcome m, 0 < mass pmB b' →
            (∏ i : Fin m, face bl (⟨F i b', hF_bd i b'⟩ : I)) =
            ∏ i : Fin m, face bl (⟨F i (extB b), hF_bd i (extB b)⟩ : I) := by
          intro b' hb'
          apply Finset.prod_congr rfl; intro i _
          have hfeq := hF_onE i b' (extB b)
            (fun d hd => by
              dsimp only [extB]; simp only [hd, ↓reduceDIte]
              have hs := support.mp hb' d
              dsimp only [pmB] at hs; rw [dif_pos hd] at hs
              cases hbd : b ⟨d, hd⟩ <;> cases hbd' : b' d <;> simp [hbd, hbd', prob] at hs ⊢)
          exact congrArg (face bl) (Subtype.ext hfeq)
        change ∑ b', mass pmB b' * (∏ i : Fin m, face bl (⟨F i b', hF_bd i b'⟩ : I)) = _
        have hsum : ∑ b', mass pmB b' * (∏ i : Fin m, face bl (⟨F i b', hF_bd i b'⟩ : I)) =
            ∑ b', mass pmB b' * (∏ i : Fin m, face bl (⟨F i (extB b), hF_bd i (extB b)⟩ : I)) :=
          Finset.sum_congr rfl fun b' _ => by
            rcases (mass_good pmB b').eq_or_lt with h0 | hpos
            · rw [← h0, zero_mul, zero_mul]
            · rw [hconst b' hpos]
        rw [hsum, ← Finset.sum_mul, show ∑ b', mass pmB b' = 1 by simpa [avg] using avg_one pmB, one_mul]
      exact hpure
    change avg p (unanimous t S bl) = _
    rw [hstep1, hstep2]
    let eFun : (En → Bool) ≃ (E → Bool) := Equiv.arrowCongr eEn.symm (Equiv.refl Bool)
    rw [← Equiv.sum_comp eFun.symm]
    apply Finset.sum_congr rfl; intro b _
    have hpb : (∏ d : En, prob (p d.1) (eFun.symm b d)) = ∏ dm : E, prob (pm dm.1) (b dm) := by
      rw [← Equiv.prod_comp eEn]
      apply Finset.prod_congr rfl; intro dm _
      have he : eFun.symm b (eEn dm) = b dm := by
        change b (eEn.symm (eEn dm)) = b dm
        rw [eEn.symm_apply_apply]
      rw [he]; rfl
    have hpf : (fun d => if h : d ∈ En then (if eFun.symm b ⟨d, h⟩ then (1 : I) else 0) else p d) =
        pfix (extB b) := by
      funext d; dsimp only [pfix, extB]
      by_cases h : ∃ dm ∈ E, dieV dm = d
      · have hEn : d ∈ En := by obtain ⟨dm, hdm, rfl⟩ := h; exact Finset.mem_image_of_mem dieV hdm
        rw [dif_pos hEn, dif_pos h]
        have hch := (Exists.choose_spec h)
        have hval : eFun.symm b ⟨d, hEn⟩ = b ⟨h.choose, hch.1⟩ := by
          have hsub : eEn ⟨h.choose, hch.1⟩ = ⟨d, hEn⟩ := Subtype.ext hch.2
          change b (eEn.symm ⟨d, hEn⟩) = b ⟨h.choose, hch.1⟩
          rw [← hsub, eEn.symm_apply_apply]
        simp only [hval, hch.1, ↓reduceDIte]
      · have hEn : d ∉ En := fun hm => by
          obtain ⟨dm, hdm, hdeq⟩ := Finset.mem_image.mp hm; exact h ⟨dm, hdm, hdeq⟩
        rw [dif_neg hEn, dif_neg h]
    rw [hpb, hpf, hprod_eq]
  refine ⟨q, tm, htm, hlive, ?_, ?_⟩
  · rw [hcol_eq true]; simpa [BinaryReduction.Rigidity.allProb, face] using hH
  · rw [hcol_eq false]; simpa [BinaryReduction.Rigidity.allProb, face] using hT

private lemma c7_from_binary (h : ∀ (q : Die 7 → I) (u : Table 7), Admissible u →
    (∀ e∈live q, ∃ i : Fin 7, e.val = {i,i+1}) →
    ∀ (k : ℕ) (a : I) (c : ℝ), IsGreatest (groupPairsValues (k+2)) c →
      min ((a:ℝ)^k*headPoly q u) ((1-(a:ℝ))^k*tailPoly q u) ≤ c)
    {n k : ℕ} (_ho : Odd n) (_hn : 7 ≤ n) (h7k : n = 7 + 2 * k)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)} (_hS : S.card = 7)
    (v : Fin 7 → Fin n) (hv_inj : Function.Injective v) (hSeq : S = Finset.univ.image v)
    (hc7 : ∀ i j : Fin 7, Adj p (v i) (v j) ↔ (j = i + 1 ∨ i = j + 1))
    (a : I) {w : ℝ} (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    floorPay p t S k a ≤ w := by
  classical
  have hmk : (n - 3) / 2 = k + 2 := by omega
  let pair (i : Fin 7) : Die 7 := ⟨{i, i + 1}, Finset.card_pair fun h => by fin_cases i <;> simp at h⟩
  let E : Finset (Die 7) := Finset.univ.image pair
  have hcovE : BinaryReduction.Sparse.Covers E := fun i =>
    ⟨pair i, Finset.mem_image_of_mem pair (Finset.mem_univ i), by simp [pair]⟩
  have hcov_in : ∀ d ∈ liveIn p S, ∃ dm ∈ E, dm.val.image v = d.val := by
    intro d hd
    have hdl := (Finset.mem_filter.mp hd).1
    have hds := (Finset.mem_filter.mp hd).2
    obtain ⟨x, y, hxy, hdeq⟩ := Finset.card_eq_two.mp d.property
    have hxS : x ∈ S := hds (by rw [hdeq]; simp)
    have hyS : y ∈ S := hds (by rw [hdeq]; simp)
    rw [hSeq] at hxS hyS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxS
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyS
    have h1 := (hc7 i j).mp ⟨d, hdl, by rw [hdeq]; simp, by rw [hdeq]; simp, hxy⟩
    rcases h1 with rfl | rfl
    · exact ⟨pair i, Finset.mem_image_of_mem pair (Finset.mem_univ i), by simp [pair, hdeq]⟩
    · exact ⟨pair j, Finset.mem_image_of_mem pair (Finset.mem_univ j), by simp [pair, hdeq, Finset.pair_comm]⟩
  obtain ⟨q7, t7, ht7, hlive7, hH_le, hT_le⟩ := reduce_to_binK p t v hv_inj hSeq E hcovE hcov_in
  have hfp_le : floorPay p t S k a ≤
      min ((a : ℝ) ^ k * headPoly q7 t7) ((1 - (a : ℝ)) ^ k * tailPoly q7 t7) :=
    min_le_min (mul_le_mul_of_nonneg_left hH_le (pow_nonneg a.property.1 k))
      (mul_le_mul_of_nonneg_left hT_le (pow_nonneg (sub_nonneg.mpr a.property.2) k))
  apply hfp_le.trans
  rw [hmk] at hw
  refine h q7 t7 ht7 ?_ k a w hw
  intro e he
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (hlive7 he)
  exact ⟨i,hi ▸ (show (pair i).val={i,i+1} from rfl)⟩

end
end C7Core

open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel OddConnected C7Core

private def NoPairPeel {n : ℕ} (p : Die n → I) (t : Table n) (S : Finset (Fin n)) : Prop :=
  ∀ (i j : Fin n) (A : Finset (Fin n)), i ≠ j → i ∉ A → j ∉ A →
    S = insert i (insert j A) →
    ¬ ∃ a : I, ∀ b : Bool, col p t (insert i (insert j A)) b ≤ prob a b * col p t A b

private def LiveConnected {n : ℕ} (p : Die n → I) (S : Finset (Fin n)) : Prop :=
  ∀ T : Finset (Fin n), T ⊆ S → T.Nonempty → T ≠ S →
    ∃ i ∈ T, ∃ j ∈ S \ T, Adj p i j

private lemma terminal_min_deg_ge_two {n : ℕ} (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hterm : SignedPair.terminal p t S) (hhall : HallFree p S) :
    ∀ i ∈ S, 2 ≤ (adjSet p S i).card := by
  intro i hi
  have hpos := hhall.deg_pos hi
  by_contra hlt
  have h1 : (adjSet p S i).card = 1 := by omega
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp h1
  have hb_mem : b ∈ adjSet p S i := by rw [hb_eq]; simp
  obtain ⟨hbS, hib⟩ := mem_adjSet.mp hb_mem
  let A : Finset (Fin n) := S \ {i, b}
  have hiA : i ∉ A := by simp [A]
  have hbA : b ∉ A := by simp [A]
  have hSA : S = insert i (insert b A) := by
    ext x; simp only [A, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    by_cases hxi : x = i
    · subst hxi; simp [hi]
    · by_cases hxb : x = b
      · subst hxb; simp [hbS]
      · simp [hxi, hxb]
  have hbd := leaf_pair_bound p t hi hbS hib.ne hb_eq
  have hpass : SignedPair.passes p t A i b := by
    rw [SignedPair.passes_iff p t hib.ne hiA hbA]
    refine ⟨⟨avg p (fun z => face true (t i fun d => z d.val)), avg_face_range p t true i⟩, fun bl => ?_⟩
    have hu := hbd bl
    change col p t S bl ≤ _ * col p t A bl at hu
    rw [← hSA]
    exact hu
  exact hterm i b A hib.ne hiA hbA hSA hpass

private def StrictHall2 {n : ℕ} (p : Die n → I) (S : Finset (Fin n)) : Prop :=
  ∀ A C : Finset (Fin n), A ⊆ S → C ⊆ S → 2 ≤ A.card →
    (∀ i ∈ A, ∀ j ∈ A, ¬ Adj p i j) →
    (∀ i ∈ A, ∀ j ∈ S, Adj p i j → j ∈ C) → A.card + 1 ≤ C.card

def H1 : Prop :=
  ∀ (q : Die 7 → I) (u : Table 7), Admissible u →
    (∀ e∈live q, ∃ i : Fin 7, e.val = {i,i+1}) →
    ∀ (k : ℕ) (a : I) (c : ℝ), IsGreatest (groupPairsValues (k+2)) c →
      min ((a:ℝ)^k*headPoly q u) ((1-(a:ℝ))^k*tailPoly q u) ≤ c

def H2 : Prop :=
  ∀ (n : ℕ), Odd n → 7 ≤ n →
  ∀ (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (r : I) (k : ℕ),
    Admissible t → n = S.card + 2 * k → S.card = 7 →
    HallFree p S → (∀ i ∈ S, 2 ≤ (adjSet p S i).card) → LiveConnected p S → StrictHall2 p S → (liveIn p S).card = 8 →
    ∀ c, IsGreatest (groupPairsValues ((n - 3) / 2)) c →
      min ((r : ℝ) ^ k * col p t S true) ((1 - (r : ℝ)) ^ k * col p t S false) ≤ c

def H3 : Prop :=
  ∀ (n : ℕ), Odd n → 7 ≤ n →
  ∀ (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (r : I) (k : ℕ),
    Admissible t → n = S.card + 2 * k → S.card = 7 → NoPairPeel p t S →
    HallFree p S → (∀ i ∈ S, 2 ≤ (adjSet p S i).card) → LiveConnected p S → StrictHall2 p S → 9 ≤ (liveIn p S).card →
    ∀ c, IsGreatest (groupPairsValues ((n - 3) / 2)) c →
      min ((r : ℝ) ^ k * col p t S true) ((1 - (r : ℝ)) ^ k * col p t S false) ≤ c

def H4 : Prop :=
  ∀ (n : ℕ), Odd n → 9 ≤ n →
  ∀ (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (r : I) (k : ℕ),
    Admissible t → n = S.card + 2 * k → 9 ≤ S.card → NoPairPeel p t S →
    HallFree p S → (∀ i ∈ S, 2 ≤ (adjSet p S i).card) →
    ∀ c, IsGreatest (groupPairsValues ((n - 3) / 2)) c →
      min ((r : ℝ) ^ k * col p t S true) ((1 - (r : ℝ)) ^ k * col p t S false) ≤ c

theorem main : H1 → H2 → H3 → H4 → OMA.R_matching_pennies_pairwise_shared_dice_R3.H2 := by
  intro hc7 h1 h2 h3 n ho hn p t S r k ht hcard hS7 hterm c hc
  by_contra! hgt
  have hfp : c < floorPay p t S k r := hgt
  have hoddS : Odd S.card := by obtain ⟨m, rfl⟩ := ho; exact ⟨m - k, by omega⟩
  have hhall : HallFree p S := by
    obtain ⟨m', hm'⟩ : ∃ m', S.card = 2 * m' + 3 := ⟨(S.card - 3) / 2, by obtain ⟨q, hq⟩ := hoddS; omega⟩
    exact (odd_liveIn_ge_of_gt ho hn p t hcard hm' rfl hc r hfp).1
  have hdeg2 : ∀ i ∈ S, 2 ≤ (adjSet p S i).card := terminal_min_deg_ge_two p t hterm hhall
  have hnp : NoPairPeel p t S := by
    intro i j A hij hi hj hSA hp
    exact hterm i j A hij hi hj hSA ((passes_iff p t hij hi hj).mpr hp)
  by_cases hS7eq : S.card = 7
  · have hn7 : 7 ≤ n := by omega
    have hconn : LiveConnected p S := by
      intro T hTS hTne hTneq
      by_contra hno
      push Not at hno
      have hdisj : Disjoint T (S \ T) := Finset.disjoint_sdiff
      have hAB : S = T ∪ (S \ T) := (Finset.union_sdiff_of_subset hTS).symm
      have hBne : (S \ T).Nonempty := Finset.sdiff_nonempty.mpr fun h => hTneq (Finset.Subset.antisymm hTS h)
      exact (seven_terminal_connected ho hn7 p t hterm hcard hS7eq hAB hdisj hTne hBne hno r hc).not_gt hfp
    have hstrong : StrictHall2 p S :=
      fun _ _ hA hC h2' hh hN => seven_strict_hall_ge_two ho hn7 p t hcard hS7eq hA hC h2' hh hN r hc hfp
    have hge7 : 7 ≤ (liveIn p S).card := by
      have hsum := sum_deg_eq_two_edges p S
      have h14 : 14 ≤ ∑ i ∈ S, (adjSet p S i).card := by
        calc 14 = ∑ _i ∈ S, 2 := by rw [Finset.sum_const, hS7eq]; norm_num
          _ ≤ ∑ i ∈ S, (adjSet p S i).card := Finset.sum_le_sum fun i hi => hdeg2 i hi
      omega
    have hge8 : 8 ≤ (liveIn p S).card := by
      by_contra! hle7
      have heq7 : (liveIn p S).card = 7 := by omega
      have hsum := sum_deg_eq_two_edges p S
      have hdeg2_eq : ∀ i ∈ S, (adjSet p S i).card = 2 := by
        intro i hi; by_contra hne
        have h3 : 3 ≤ (adjSet p S i).card := by have := hdeg2 i hi; omega
        have h15 : 15 ≤ ∑ j ∈ S, (adjSet p S j).card := by
          rw [← Finset.add_sum_erase S _ hi]
          have h12 : 12 ≤ ∑ j ∈ S.erase i, (adjSet p S j).card := by
            calc 12 = ∑ _j ∈ S.erase i, 2 := by rw [Finset.sum_const, Finset.card_erase_of_mem hi, hS7eq]; norm_num
              _ ≤ ∑ j ∈ S.erase i, (adjSet p S j).card := Finset.sum_le_sum fun j hj => hdeg2 j (Finset.mem_of_mem_erase hj)
          omega
        omega
      classical
      let eS := Finset.equivFinOfCardEq hS7eq
      let v : Fin 7 → Fin n := fun i => (eS.symm i).1
      have hv_inj : Function.Injective v := fun i j h => eS.symm.injective (Subtype.ext h)
      have hSeq : S = Finset.univ.image v := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, v]
        exact ⟨fun hx => ⟨eS ⟨x, hx⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (eS.symm i).2⟩
      let q7 : Die 7 → I := fun d => p ⟨d.val.image v, by rw [Finset.card_image_of_injective _ hv_inj, d.property]⟩
      have hadj_q7 (i j : Fin 7) : Adj q7 i j ↔ Adj p (v i) (v j) := by
        constructor
        · rintro ⟨d, hd, hi, hj, hne⟩
          refine ⟨⟨d.val.image v, by rw [Finset.card_image_of_injective _ hv_inj, d.property]⟩, by simpa [q7,mem_live] using hd,
            Finset.mem_image_of_mem v hi, Finset.mem_image_of_mem v hj, fun h => hne (hv_inj h)⟩
        · rintro ⟨d, hd, hi, hj, hne⟩
          have hsub : d.val = {v i, v j} := die_pair_eq hi hj hne
          have hne' : i ≠ j := fun h => hne (congrArg v h)
          let d7 : Die 7 := ⟨{i, j}, Finset.card_pair hne'⟩
          have hd_eq : (⟨d7.val.image v, by rw [Finset.card_image_of_injective _ hv_inj, d7.property]⟩ : Die n) = d := by
            apply Subtype.ext; rw [hsub]; ext x; simp [d7]
          refine ⟨d7, ?_, by simp [d7], by simp [d7], hne'⟩
          rw [mem_live]; dsimp only [q7]; rw [hd_eq]; exact mem_live.mp hd
      have hdeg2_q7 (i : Fin 7) : (adjSet q7 Finset.univ i).card = 2 := by
        have himg : (adjSet q7 Finset.univ i).image v = adjSet p S (v i) := by
          ext x; simp only [Finset.mem_image, mem_adjSet, Finset.mem_univ, true_and, hadj_q7]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨(eS.symm j).2, hj⟩
          · rintro ⟨hxS, hax⟩; refine ⟨eS ⟨x, hxS⟩, ?_, by simp [v]⟩; simpa [v] using hax
        rw [← Finset.card_image_of_injective _ hv_inj, himg]; exact hdeg2_eq (v i) (eS.symm i).2
      rcases seven_eq_seven_classify q7 hdeg2_q7 with ⟨u, hu_inj, hu_adj⟩ | ⟨u, hu_inj, hu_adj⟩
      · have hle := c7_from_binary (k:=k) hc7 ho hn7 (by omega) p t hS7eq (v ∘ u) (hv_inj.comp hu_inj)
          (by rw [hSeq]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
              have hub := Finite.injective_iff_bijective.mp hu_inj
              exact ⟨fun ⟨i, hi⟩ => ⟨(hub.2 i).choose, by rw [(hub.2 i).choose_spec]; exact hi⟩, fun ⟨j, hj⟩ => ⟨u j, hj⟩⟩)
          (fun i j => by simpa [Function.comp_apply, hadj_q7] using hu_adj i j) r hc
        exact hle.not_gt hfp
      · let A : Finset (Fin n) := ({3, 4, 5, 6} : Finset (Fin 7)).image (v ∘ u)
        have hAsub : A ⊆ S := fun x hx => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (eS.symm (u i)).2
        have hAne : A.Nonempty := ⟨v (u 3), Finset.mem_image_of_mem _ (by simp)⟩
        have hAneS : A ≠ S := fun h => by
          have := congrArg Finset.card h
          rw [hS7eq, Finset.card_image_of_injective _ (hv_inj.comp hu_inj)] at this
          simp at this
        obtain ⟨x, hxA, y, hySA, hxy⟩ := hconn A hAsub hAne hAneS
        obtain ⟨ix, hix, rfl⟩ := Finset.mem_image.mp hxA
        have hyS : y ∈ S := (Finset.mem_sdiff.mp hySA).1
        have hynA : y ∉ A := (Finset.mem_sdiff.mp hySA).2
        have hvu_bij := Finite.injective_iff_bijective.mp hu_inj
        obtain ⟨iy, hiy⟩ := hvu_bij.2 (eS ⟨y, hyS⟩)
        have hy_eq : v (u iy) = y := by simp [v, hiy]
        have hadj_u : Adj q7 (u ix) (u iy) := (hadj_q7 (u ix) (u iy)).mpr (hy_eq.symm ▸ hxy)
        have h1 := (hu_adj ix iy).mp hadj_u
        have hiy4 : iy ∈ ({3, 4, 5, 6} : Finset (Fin 7)) := by
          revert hix h1; fin_cases ix <;> fin_cases iy <;> decide
        exact hynA (hy_eq ▸ Finset.mem_image_of_mem (v ∘ u) hiy4)
    rcases (by omega : (liveIn p S).card = 8 ∨ 9 ≤ (liveIn p S).card) with h8 | h9
    · exact (not_lt.mpr (h1 n ho hn7 p t S r k ht hcard hS7eq hhall hdeg2 hconn hstrong h8 c hc)) hgt
    · exact (not_lt.mpr (h2 n ho hn7 p t S r k ht hcard hS7eq hnp hhall hdeg2 hconn hstrong h9 c hc)) hgt
  · have hS9 : 9 ≤ S.card := by obtain ⟨q, hq⟩ := hoddS; omega
    have hn9 : 9 ≤ n := by omega
    exact (not_lt.mpr (h3 n ho hn9 p t S r k ht hcard hS9 hnp hhall hdeg2 c hc)) hgt

end OMA.R_matching_pennies_pairwise_shared_dice_R3_H2_R1
