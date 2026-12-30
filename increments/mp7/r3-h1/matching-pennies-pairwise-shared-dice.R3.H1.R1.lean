import OMAReductions.R_matching_pennies_pairwise_shared_dice_R3
import Mathlib

/-!
Liuning Peng (@Magicalliuning), with AI assistance from Antigravity and OpenAI Codex
in derivation, formalization and verification. The parent reduction is R3.
The game is due to Brice, Henzinger and Thejaswini. Wang's counterexample applies
to the earlier fair-pair formula. The refined question is due to @cole-dav and
the original Lean declarations are by @cenyejinxi.

Reduction of `matching-pennies-pairwise-shared-dice.R3.H1` (at most 5 remaining
players in a terminal subset for any odd team size `n = |S| + 2k ≥ 5`).

Eliminates inline:
1. All `|S| ≤ 3` witnesses (including `K₃ + m' K₂`) via two-sided Finner and exact
   three-player Pareto domination.
2. All Hall-violating 5-player subsets (`|N_S(I)| < |I|`).
3. All 5-player subsets containing a vertex of live degree `< 2` via universal
   leaf-pair peeling (allowing arbitrary crossing edges from the neighbor).
4. All induced 5-cycles `C₅` (`|liveIn p S| = 5`) via `H * T ≤ 17/1000 < (2197/8000)² / 4`.

Splits the remaining `|S| = 5`, Hall-free, `minDeg ≥ 2` witnesses with `|liveIn p S| ≥ 6`
into three hypotheses:
- `H1`: `|liveIn p S| = 6` (Bowtie and `C₅ + chord`).
- `H2`: `|liveIn p S| = 7` (the two 7-edge 5-vertex graphs).
- `H3`: `8 ≤ |liveIn p S|` (`K₅ - P₃`, `K₅ - 2K₂`, `K₅ - e`, `K₅`), preserving `NoPairPeel`.
-/

namespace OMA.R_matching_pennies_pairwise_shared_dice_R3_H1_R1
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

/-- Every 5-player subset beating `max groupPairsValues m` (for any odd `n = 5 + 2k ≥ 5`)
is Hall-free, has minimum internal live degree ≥ 2, and therefore has ≥ 5 live internal edges. -/
theorem five_min_deg_ge_two {n k : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (hS : S.card = 5) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w)
    (hgt : w < floorPay p t S k a) :
    HallFree p S ∧ (∀ i ∈ S, 2 ≤ (adjSet p S i).card) ∧ 5 ≤ (liveIn p S).card := by
  have hh : HallFree p S := (odd_liveIn_ge_of_gt ho hn p t hs (m' := 1) (by omega) rfl hw a hgt).1
  have hdeg : ∀ i ∈ S, 2 ≤ (adjSet p S i).card := by
    intro i hi
    have hpos := hh.deg_pos hi
    by_contra! hlt
    have h1 : (adjSet p S i).card = 1 := by omega
    obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp h1
    have hj_mem : j ∈ adjSet p S i := by rw [hj_eq]; simp
    obtain ⟨hjS, hij⟩ := mem_adjSet.mp hj_mem
    obtain ⟨u, hu⟩ := leaf_peel p t hi hjS hij.ne hj_eq a
    let S' := S \ {i, j}
    have hS'_card : S'.card = 3 := by
      have hc : S'.card + ({i, j} : Finset (Fin n)).card = S.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hjS))
      rw [Finset.card_pair hij.ne, hS] at hc
      omega
    have hge5 := witness_card_ge_five ho hn p t (S := S') (k := k + 1) (by omega) u hw (hgt.trans_le hu)
    omega
  have hedge : 5 ≤ (liveIn p S).card := by
    have hhand := sum_deg_eq_two_edges p S
    have hsum : 10 ≤ ∑ i ∈ S, (adjSet p S i).card := by
      calc
        10 = ∑ _i ∈ S, 2 := by simp [hS]
        _ ≤ ∑ i ∈ S, (adjSet p S i).card := Finset.sum_le_sum hdeg
    omega
  exact ⟨hh, hdeg, hedge⟩

/-- Predicate stating that the live edges inside `S` form an induced 5-cycle `C_5`. -/
private def IsC5 {n : ℕ} (p : Die n → I) (S : Finset (Fin n)) : Prop :=
  ∃ e : Fin 5 → Fin n, Function.Injective e ∧
    S = Finset.univ.image e ∧
    ∀ i j : Fin 5, Adj p (e i) (e j) ↔ (j = i + 1 ∨ i = j + 1)

/-- Any 5-vertex graph with minimum degree ≥ 2 and exactly 5 edges is a 5-cycle `C_5`. -/
theorem five_eq_five_is_c5 {n : ℕ} (p : Die n → I) {S : Finset (Fin n)}
    (hS : S.card = 5) (hdeg : ∀ i ∈ S, 2 ≤ (adjSet p S i).card)
    (he : (liveIn p S).card = 5) :
    IsC5 p S := by
  have hhand := sum_deg_eq_two_edges p S
  have hsum : ∑ i ∈ S, (adjSet p S i).card = ∑ _i ∈ S, 2 := by
    simp [hS]; omega
  have hdeg2 : ∀ i ∈ S, (adjSet p S i).card = 2 := by
    intro i hi
    by_contra hne
    have hlt : 2 < (adjSet p S i).card := lt_of_le_of_ne (hdeg i hi) (Ne.symm hne)
    have hgt := Finset.sum_lt_sum hdeg ⟨i, hi, hlt⟩
    linarith only [hsum, hgt]
  have adj_iff_eq {x y z : Fin n} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
      (hxy : Adj p x y) (hxz : Adj p x z) (hyz : y ≠ z) :
      adjSet p S x = {y, z} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset (mem_adjSet.mpr ⟨hy, hxy⟩)
        (Finset.singleton_subset_iff.mpr (mem_adjSet.mpr ⟨hz, hxz⟩))
    · rw [hdeg2 x hx, Finset.card_pair hyz]
  have other_nbr {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S) (hxy : Adj p x y) :
      ∃ z ∈ S, z ≠ x ∧ z ≠ y ∧ Adj p x z ∧ adjSet p S x = {y, z} := by
    have hmem : y ∈ adjSet p S x := mem_adjSet.mpr ⟨hy, hxy⟩
    have hc : ((adjSet p S x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem hmem, hdeg2 x hx]
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hc
    have hz_mem : z ∈ (adjSet p S x).erase y := by rw [hz_eq]; simp
    obtain ⟨hzy, hz_adj⟩ := Finset.mem_erase.mp hz_mem
    obtain ⟨hzS, hxz⟩ := mem_adjSet.mp hz_adj
    exact ⟨z, hzS, hxz.ne.symm, hzy, hxz, adj_iff_eq hx hy hzS hxy hxz hzy.symm⟩
  obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨v1, v4, hv14, hv0_eq⟩ := Finset.card_eq_two.mp (hdeg2 v0 hv0)
  obtain ⟨hv1S, h01⟩ := mem_adjSet.mp (by rw [hv0_eq]; simp : v1 ∈ adjSet p S v0)
  obtain ⟨hv4S, h04⟩ := mem_adjSet.mp (by rw [hv0_eq]; simp : v4 ∈ adjSet p S v0)
  obtain ⟨v2, hv2S, hv21, hv20, h12, hv1_eq⟩ := other_nbr hv1S hv0 h01.symm
  have hv24 : v2 ≠ v4 := by
    intro h24
    subst v2
    have hsub : {v0, v1, v4} ⊆ S :=
      Finset.insert_subset hv0 (Finset.insert_subset hv1S (Finset.singleton_subset_iff.mpr hv4S))
    have hc3 : ({v0, v1, v4} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01.ne, h04.ne]), Finset.card_pair hv14]
    have hrem : (S \ {v0, v1, v4}).card = 2 := by
      have := Finset.card_sdiff_add_card_eq_card hsub; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (S \ {v0, v1, v4}).card)
    obtain ⟨hxS, hxn⟩ := Finset.mem_sdiff.mp hx
    have hv4_eq := adj_iff_eq hv4S hv0 hv1S h04.symm h12.symm h01.ne
    have hsubx : adjSet p S x ⊆ (S \ {v0, v1, v4}).erase x := by
      intro w hw
      obtain ⟨hwS, hxw⟩ := mem_adjSet.mp hw
      refine Finset.mem_erase.mpr ⟨hxw.ne.symm, Finset.mem_sdiff.mpr ⟨hwS, ?_⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (hw_eq | hw_eq | hw_eq) <;> rw [hw_eq] at hxw
      · have hm : x ∈ adjSet p S v0 := mem_adjSet.mpr ⟨hxS, hxw.symm⟩
        rw [hv0_eq, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hxn (by rcases hm with rfl | rfl <;> simp)
      · have hm : x ∈ adjSet p S v1 := mem_adjSet.mpr ⟨hxS, hxw.symm⟩
        rw [hv1_eq, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hxn (by rcases hm with rfl | rfl <;> simp)
      · have hm : x ∈ adjSet p S v4 := mem_adjSet.mpr ⟨hxS, hxw.symm⟩
        rw [hv4_eq, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hxn (by rcases hm with rfl | rfl <;> simp)
    have hle := Finset.card_le_card hsubx
    rw [hdeg2 x hxS, Finset.card_erase_of_mem hx, hrem] at hle
    omega
  obtain ⟨v3, hv3S, hv32, hv31, h23, hv2_eq⟩ := other_nbr hv2S hv1S h12.symm
  have hv30 : v3 ≠ v0 := by
    intro h30; subst v3
    have hm : v2 ∈ adjSet p S v0 := mem_adjSet.mpr ⟨hv2S, h23.symm⟩
    rw [hv0_eq, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact hv21 h
    · exact hv24 h
  have hv34 : v3 ≠ v4 := by
    intro h34; subst v3
    have hsub : {v0, v1, v2, v4} ⊆ S :=
      Finset.insert_subset hv0 (Finset.insert_subset hv1S
        (Finset.insert_subset hv2S (Finset.singleton_subset_iff.mpr hv4S)))
    have hc4 : ({v0, v1, v2, v4} : Finset (Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h01.ne, hv20.symm, h04.ne]),
        Finset.card_insert_of_notMem (by simp [hv21.symm, hv14]),
        Finset.card_pair hv24]
    have hrem : (S \ {v0, v1, v2, v4}).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card hsub; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (S \ {v0, v1, v2, v4}).card)
    obtain ⟨hxS, hxn⟩ := Finset.mem_sdiff.mp hx
    have hv4_eq := adj_iff_eq hv4S hv0 hv2S h04.symm h23.symm hv20.symm
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hdeg2 x hxS]; decide : 0 < (adjSet p S x).card)
    obtain ⟨hwS, hxw⟩ := mem_adjSet.mp hw
    have hwx : w ∉ ({v0, v1, v2, v4} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (hw_eq | hw_eq | hw_eq | hw_eq) <;> rw [hw_eq] at hxw
      · have hm : x ∈ adjSet p S v0 := mem_adjSet.mpr ⟨hxS, hxw.symm⟩
        rw [hv0_eq, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hxn (by rcases hm with rfl | rfl <;> simp)
      · have hm : x ∈ adjSet p S v1 := mem_adjSet.mpr ⟨hxS, hxw.symm⟩
        rw [hv1_eq, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hxn (by rcases hm with rfl | rfl <;> simp)
      · have hm : x ∈ adjSet p S v2 := mem_adjSet.mpr ⟨hxS, hxw.symm⟩
        rw [hv2_eq, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hxn (by rcases hm with rfl | rfl <;> simp)
      · have hm : x ∈ adjSet p S v4 := mem_adjSet.mpr ⟨hxS, hxw.symm⟩
        rw [hv4_eq, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hxn (by rcases hm with rfl | rfl <;> simp)
    have hboth : ({x, w} : Finset (Fin n)) ⊆ S \ {v0, v1, v2, v4} :=
      Finset.insert_subset hx (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hwS, hwx⟩))
    have hle := Finset.card_le_card hboth
    rw [Finset.card_pair hxw.ne, hrem] at hle
    omega
  obtain ⟨u, huS, hu4, hu0, h4u, hv4_eq⟩ := other_nbr hv4S hv0 h04.symm
  have hu3 : u = v3 := by
    have hsub : {v0, v1, v2, v3, v4} ⊆ S :=
      Finset.insert_subset hv0 (Finset.insert_subset hv1S
        (Finset.insert_subset hv2S (Finset.insert_subset hv3S
          (Finset.singleton_subset_iff.mpr hv4S))))
    have hc5 : ({v0, v1, v2, v3, v4} : Finset (Fin n)).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [h01.ne, hv20.symm, hv30.symm, h04.ne]),
        Finset.card_insert_of_notMem (by simp [hv21.symm, hv31.symm, hv14]),
        Finset.card_insert_of_notMem (by simp [hv32.symm, hv24]),
        Finset.card_pair hv34]
    have hSeq : S = {v0, v1, v2, v3, v4} := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    rw [hSeq] at huS
    simp only [Finset.mem_insert, Finset.mem_singleton] at huS
    rcases huS with hu_eq | hu_eq | hu_eq | hu_eq | hu_eq
    · exact (hu0 hu_eq).elim
    · rw [hu_eq] at h4u
      have hm : v4 ∈ adjSet p S v1 := mem_adjSet.mpr ⟨hv4S, h4u.symm⟩
      rw [hv1_eq, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact (h04.ne h.symm).elim
      · exact (hv24 h.symm).elim
    · rw [hu_eq] at h4u
      have hm : v4 ∈ adjSet p S v2 := mem_adjSet.mpr ⟨hv4S, h4u.symm⟩
      rw [hv2_eq, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact (hv14 h.symm).elim
      · exact (hv34 h.symm).elim
    · exact hu_eq
    · exact (hu4 hu_eq).elim
  subst u
  have hv3_eq : adjSet p S v3 = {v2, v4} :=
    adj_iff_eq hv3S hv2S hv4S h23.symm h4u.symm hv24
  let e : Fin 5 → Fin n := ![v0, v1, v2, v3, v4]
  have he_inj : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [e, h01.ne, h04.ne, h01.ne.symm, h04.ne.symm, hv14.symm,
        hv20.symm, hv21.symm, hv24.symm, hv30.symm, hv31.symm, hv32.symm, hv34.symm]
  have hSeq : S = Finset.univ.image e := by
    apply Finset.eq_of_subset_of_card_le _ (by
      rw [Finset.card_image_of_injective _ he_inj]; simp [hS])
    intro x hx
    have hsub : Finset.univ.image e ⊆ S := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      fin_cases i <;> simp [e, hv0, hv1S, hv2S, hv3S, hv4S]
    have hc : (Finset.univ.image e).card = S.card := by
      rw [Finset.card_image_of_injective _ he_inj]; simp [hS]
    have heq := Finset.eq_of_subset_of_card_le hsub hc.ge
    rwa [heq]
  have he_mem (i : Fin 5) : e i ∈ S := by
    rw [hSeq]; exact Finset.mem_image_of_mem e (Finset.mem_univ i)
  refine ⟨e, he_inj, hSeq, ?_⟩
  intro i j
  have hiff : Adj p (e i) (e j) ↔ e j ∈ adjSet p S (e i) := by
    rw [mem_adjSet]; exact ⟨fun h => ⟨he_mem j, h⟩, And.right⟩
  rw [hiff]
  fin_cases i <;> fin_cases j <;>
    simp [e, hv0_eq, hv1_eq, hv2_eq, hv3_eq, hv4_eq,
      h01.ne, h04.ne, hv14, hv20, hv21, hv24, hv30, hv31, hv32, hv34,
      h01.ne.symm, h04.ne.symm, hv14.symm, hv20.symm, hv21.symm, hv24.symm,
      hv30.symm, hv31.symm, hv32.symm, hv34.symm]


end
end LeafPeel
namespace CycleFive
open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel
noncomputable section

/-! ## 1. Elementary algebraic bounds for C_5 canonical patterns -/

/-- The symmetric C_5 objective `s^5 (1-s)^3 (1 + 3s + s^2) ≤ 17/1000` on `[0, 1]`. -/
lemma c5_poly_1d_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    s ^ 5 * (1 - s) ^ 3 * (1 + 3 * s + s ^ 2) ≤ 17 / 1000 := by
  let f : ℝ → ℝ := fun x => x ^ 5 * (1 - x) ^ 3 * (1 + 3 * x + x ^ 2)
  let q : ℝ → ℝ := fun x => 1 + 2 * x - 4 * x ^ 2 - 2 * x ^ 3
  have hderiv (x : ℝ) : HasDerivAt f (5 * x ^ 4 * (1 - x) ^ 2 * q x) x := by
    have h1 : HasDerivAt (fun y : ℝ => y ^ 5) (5 * x ^ 4) x := hasDerivAt_pow 5 x
    have h2 : HasDerivAt (fun y : ℝ => (1 - y) ^ 3) (-(3 * (1 - x) ^ 2)) x := by
      have hh : HasDerivAt (fun y : ℝ => (1 : ℝ) - y) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by norm_num)
      exact (hh.pow 3).congr_deriv (by ring)
    have h3 : HasDerivAt (fun y : ℝ => 1 + 3 * y + y ^ 2) (3 + 2 * x) x := by
      have ha : HasDerivAt (fun y : ℝ => 1 + 3 * y) 3 x :=
        ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul 3)).congr_deriv (by norm_num)
      have hb : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x :=
        (hasDerivAt_pow 2 x).congr_deriv (by ring)
      exact ha.add hb
    exact ((h1.mul h2).mul h3).congr_deriv (by dsimp [q]; ring)
  have hq_pos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 66 / 100) : 0 ≤ q x := by
    have hc : q (66 / 100) = 1 + 2 * (66 / 100) - 4 * (66 / 100) ^ 2 - 2 * (66 / 100) ^ 3 := rfl
    have hid : q x = (1 - x / (66 / 100)) * 1 + (x / (66 / 100)) * q (66 / 100) +
        x * (66 / 100 - x) * (4 + 2 * (66 / 100) + 2 * x) := by dsimp [q]; ring
    have h1 : 0 ≤ q (66 / 100) := by norm_num [q]
    have h2 : 0 ≤ 1 - x / (66 / 100) := by linarith
    have h3 : 0 ≤ x / (66 / 100) := by positivity
    have h4 : 0 ≤ x * (66 / 100 - x) * (4 + 2 * (66 / 100) + 2 * x) := by
      exact mul_nonneg (mul_nonneg hx0 (sub_nonneg.mpr hx1)) (by linarith)
    linarith only [hid, mul_nonneg h2 (zero_le_one : (0 : ℝ) ≤ 1), mul_nonneg h3 h1, h4]
  have hq_neg {x : ℝ} (hx0 : 661 / 1000 ≤ x) (hx1 : x ≤ 1) : q x ≤ 0 := by
    have h1 : q (661 / 1000) ≤ 0 := by norm_num [q]
    have hid : q (661 / 1000) - q x =
        (x - 661 / 1000) * (2 * (x ^ 2 + (661 / 1000) * x + (661 / 1000) ^ 2) +
          4 * (x + 661 / 1000) - 2) := by dsimp [q]; ring
    have h2 : 0 ≤ 2 * (x ^ 2 + (661 / 1000) * x + (661 / 1000) ^ 2) +
        4 * (x + 661 / 1000) - 2 := by nlinarith only [hx0]
    linarith only [h1, hid, mul_nonneg (sub_nonneg.mpr hx0) h2]
  by_cases hlo : s ≤ 66 / 100
  · have hmono : MonotoneOn f (Set.Icc 0 (66 / 100)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hderiv x).deriv]
          have hI : x ∈ Set.Icc (0 : ℝ) (66 / 100) := interior_subset hx
          exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (hq_pos hI.1 hI.2))
    exact (hmono ⟨hs.1, hlo⟩ ⟨by norm_num, le_rfl⟩ hlo).trans (by norm_num [f])
  by_cases hhi : 661 / 1000 ≤ s
  · have hanti : AntitoneOn f (Set.Icc (661 / 1000) 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hderiv x).deriv]
          have hI : x ∈ Set.Icc (661 / 1000 : ℝ) 1 := interior_subset hx
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (by positivity) (sq_nonneg _)) (hq_neg hI.1 hI.2))
    exact (hanti ⟨le_rfl, by norm_num⟩ ⟨hhi, hs.2⟩ hhi).trans (by norm_num [f])
  · push Not at hlo hhi
    have h1 : s ^ 5 ≤ (661 / 1000 : ℝ) ^ 5 := pow_le_pow_left₀ hs.1 hhi.le 5
    have h2 : (1 - s) ^ 3 ≤ (34 / 100 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hs.2) (by linarith) 3
    have h3 : 1 + 3 * s + s ^ 2 ≤ 1 + 3 * (661 / 1000 : ℝ) + (661 / 1000) ^ 2 := by
      nlinarith only [hs.1, hhi]
    have hm1 := mul_le_mul h1 h2 (pow_nonneg (sub_nonneg.mpr hs.2) 3) (by positivity)
    have hm2 := mul_le_mul hm1 h3 (by nlinarith only [hs.1]) (by positivity)
    exact hm2.trans (by norm_num)

private def c5H_AAAAA (p : Fin 5 → ℝ) : ℝ := ∏ i : Fin 5, p i

private def c5T_AAAAA (p : Fin 5 → ℝ) : ℝ :=
  (∏ i : Fin 5, (1 - p i)) +
  (∑ i : Fin 5, p i * ∏ j ∈ Finset.univ.erase i, (1 - p j)) +
  (∑ i : Fin 5, p i * p (i + 2) * ∏ j ∈ (Finset.univ.erase i).erase (i + 2), (1 - p j))

lemma c5T_AAAAA_expand (p : Fin 5 → ℝ) :
    c5T_AAAAA p =
      (1 - p 0) * (1 - p 1) * (1 - p 2) * (1 - p 3) * (1 - p 4) +
      p 0 * (1 - p 1) * (1 - p 2) * (1 - p 3) * (1 - p 4) +
      (1 - p 0) * p 1 * (1 - p 2) * (1 - p 3) * (1 - p 4) +
      (1 - p 0) * (1 - p 1) * p 2 * (1 - p 3) * (1 - p 4) +
      (1 - p 0) * (1 - p 1) * (1 - p 2) * p 3 * (1 - p 4) +
      (1 - p 0) * (1 - p 1) * (1 - p 2) * (1 - p 3) * p 4 +
      p 0 * (1 - p 1) * p 2 * (1 - p 3) * (1 - p 4) +
      (1 - p 0) * p 1 * (1 - p 2) * p 3 * (1 - p 4) +
      (1 - p 0) * (1 - p 1) * p 2 * (1 - p 3) * p 4 +
      p 0 * (1 - p 1) * (1 - p 2) * p 3 * (1 - p 4) +
      (1 - p 0) * p 1 * (1 - p 2) * (1 - p 3) * p 4 := by
  unfold c5T_AAAAA
  rw [Fin.prod_univ_five, Fin.sum_univ_five, Fin.sum_univ_five]
  have e0 : (Finset.univ.erase (0 : Fin 5)) = {1, 2, 3, 4} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 5)) = {0, 2, 3, 4} := by decide
  have e2 : (Finset.univ.erase (2 : Fin 5)) = {0, 1, 3, 4} := by decide
  have e3 : (Finset.univ.erase (3 : Fin 5)) = {0, 1, 2, 4} := by decide
  have e4 : (Finset.univ.erase (4 : Fin 5)) = {0, 1, 2, 3} := by decide
  have e02 : ({1, 2, 3, 4} : Finset (Fin 5)).erase (0 + 2) = {1, 3, 4} := by decide
  have e13 : ({0, 2, 3, 4} : Finset (Fin 5)).erase (1 + 2) = {0, 2, 4} := by decide
  have e24 : ({0, 1, 3, 4} : Finset (Fin 5)).erase (2 + 2) = {0, 1, 3} := by decide
  have e30 : ({0, 1, 2, 4} : Finset (Fin 5)).erase (3 + 2) = {1, 2, 4} := by decide
  have e41 : ({0, 1, 2, 3} : Finset (Fin 5)).erase (4 + 2) = {0, 2, 3} := by decide
  rw [e0, e1, e2, e3, e4, e02, e13, e24, e30, e41]
  simp only [Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert,
    Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    show (0 : Fin 5) + 2 = 2 by decide, show (1 : Fin 5) + 2 = 3 by decide,
    show (2 : Fin 5) + 2 = 4 by decide, show (3 : Fin 5) + 2 = 0 by decide,
    show (4 : Fin 5) + 2 = 1 by decide]
  ring

lemma c5T_shift (p : Fin 5 → ℝ) (k : Fin 5) :
    c5T_AAAAA (fun i => p (i + k)) = c5T_AAAAA p := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · simp only [c5T_AAAAA_expand, add_zero]
  · simp only [c5T_AAAAA_expand, show (0 : Fin 5) + 1 = 1 by decide,
      show (1 : Fin 5) + 1 = 2 by decide, show (2 : Fin 5) + 1 = 3 by decide,
      show (3 : Fin 5) + 1 = 4 by decide, show (4 : Fin 5) + 1 = 0 by decide]; ring
  · simp only [c5T_AAAAA_expand, show (0 : Fin 5) + 2 = 2 by decide,
      show (1 : Fin 5) + 2 = 3 by decide, show (2 : Fin 5) + 2 = 4 by decide,
      show (3 : Fin 5) + 2 = 0 by decide, show (4 : Fin 5) + 2 = 1 by decide]; ring
  · simp only [c5T_AAAAA_expand, show (0 : Fin 5) + 3 = 3 by decide,
      show (1 : Fin 5) + 3 = 4 by decide, show (2 : Fin 5) + 3 = 0 by decide,
      show (3 : Fin 5) + 3 = 1 by decide, show (4 : Fin 5) + 3 = 2 by decide]; ring
  · simp only [c5T_AAAAA_expand, show (0 : Fin 5) + 4 = 4 by decide,
      show (1 : Fin 5) + 4 = 0 by decide, show (2 : Fin 5) + 4 = 1 by decide,
      show (3 : Fin 5) + 4 = 2 by decide, show (4 : Fin 5) + 4 = 3 by decide]; ring

lemma c5H_shift (p : Fin 5 → ℝ) (k : Fin 5) :
    c5H_AAAAA (fun i => p (i + k)) = c5H_AAAAA p := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · simp only [c5H_AAAAA, Fin.prod_univ_five, add_zero]
  · simp only [c5H_AAAAA, Fin.prod_univ_five, show (0 : Fin 5) + 1 = 1 by decide,
      show (1 : Fin 5) + 1 = 2 by decide, show (2 : Fin 5) + 1 = 3 by decide,
      show (3 : Fin 5) + 1 = 4 by decide, show (4 : Fin 5) + 1 = 0 by decide]; ring
  · simp only [c5H_AAAAA, Fin.prod_univ_five, show (0 : Fin 5) + 2 = 2 by decide,
      show (1 : Fin 5) + 2 = 3 by decide, show (2 : Fin 5) + 2 = 4 by decide,
      show (3 : Fin 5) + 2 = 0 by decide, show (4 : Fin 5) + 2 = 1 by decide]; ring
  · simp only [c5H_AAAAA, Fin.prod_univ_five, show (0 : Fin 5) + 3 = 3 by decide,
      show (1 : Fin 5) + 3 = 4 by decide, show (2 : Fin 5) + 3 = 0 by decide,
      show (3 : Fin 5) + 3 = 1 by decide, show (4 : Fin 5) + 3 = 2 by decide]; ring
  · simp only [c5H_AAAAA, Fin.prod_univ_five, show (0 : Fin 5) + 4 = 4 by decide,
      show (1 : Fin 5) + 4 = 0 by decide, show (2 : Fin 5) + 4 = 1 by decide,
      show (3 : Fin 5) + 4 = 2 by decide, show (4 : Fin 5) + 4 = 3 by decide]; ring

lemma c5_aaaaa_bound (p : Fin 5 → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    c5H_AAAAA p * c5T_AAAAA p ≤ 17 / 1000 := by
  let K : Set (Fin 5 → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  let F : (Fin 5 → ℝ) → ℝ := fun q => c5H_AAAAA q * c5T_AAAAA q
  have hcont : Continuous F := by
    have hH : Continuous c5H_AAAAA := by
      unfold c5H_AAAAA; exact continuous_finsetProd _ fun i _ => continuous_apply i
    have hT : Continuous c5T_AAAAA := by
      rw [show c5T_AAAAA = _ from funext c5T_AAAAA_expand]
      fun_prop
    exact hH.mul hT
  obtain ⟨q, hqK, hmax⟩ := hK.exists_isMaxOn ⟨p, fun i _ => hp i⟩ hcont.continuousOn
  have hq (i : Fin 5) : q i ∈ Set.Icc (0 : ℝ) 1 := hqK i (Set.mem_univ i)
  refine (hmax (fun i _ => hp i)).trans ?_
  change F q ≤ 17 / 1000
  by_cases h0 : ∃ i : Fin 5, q i = 0
  · obtain ⟨i, hi⟩ := h0
    have hHz : c5H_AAAAA q = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    simp [F, hHz]; norm_num
  by_cases h1 : ∃ i : Fin 5, q i = 1
  · obtain ⟨k, hk⟩ := h1
    let r : Fin 5 → ℝ := fun i => q (i + k)
    have hr (i : Fin 5) : r i ∈ Set.Icc (0 : ℝ) 1 := hq (i + k)
    have hr0 : r 0 = 1 := by simpa [r] using hk
    have hFr : F q = F r := by dsimp [F]; rw [← c5H_shift q k, ← c5T_shift q k]
    rw [hFr]
    dsimp [F]
    rw [show c5H_AAAAA r = r 1 * r 2 * r 3 * r 4 by simp [c5H_AAAAA, Fin.prod_univ_five, hr0]]
    rw [c5T_AAAAA_expand, hr0]
    have heq : (r 1 * r 2 * r 3 * r 4) *
        ((1 - 1) * (1 - r 1) * (1 - r 2) * (1 - r 3) * (1 - r 4) +
         1 * (1 - r 1) * (1 - r 2) * (1 - r 3) * (1 - r 4) +
         (1 - 1) * r 1 * (1 - r 2) * (1 - r 3) * (1 - r 4) +
         (1 - 1) * (1 - r 1) * r 2 * (1 - r 3) * (1 - r 4) +
         (1 - 1) * (1 - r 1) * (1 - r 2) * r 3 * (1 - r 4) +
         (1 - 1) * (1 - r 1) * (1 - r 2) * (1 - r 3) * r 4 +
         1 * (1 - r 1) * r 2 * (1 - r 3) * (1 - r 4) +
         (1 - 1) * r 1 * (1 - r 2) * r 3 * (1 - r 4) +
         (1 - 1) * (1 - r 1) * r 2 * (1 - r 3) * r 4 +
         1 * (1 - r 1) * (1 - r 2) * r 3 * (1 - r 4) +
         (1 - 1) * r 1 * (1 - r 2) * (1 - r 3) * r 4) =
        (r 1 * (1 - r 1)) * (r 4 * (1 - r 4)) * (r 2 * r 3 * (1 - r 2 * r 3)) := by ring
    rw [heq]
    have b1 : r 1 * (1 - r 1) ≤ 1 / 4 := by linarith only [sq_nonneg (2 * r 1 - 1)]
    have b4 : r 4 * (1 - r 4) ≤ 1 / 4 := by linarith only [sq_nonneg (2 * r 4 - 1)]
    have b23 : r 2 * r 3 * (1 - r 2 * r 3) ≤ 1 / 4 := by linarith only [sq_nonneg (2 * (r 2 * r 3) - 1)]
    have m1 := mul_le_mul b1 b4 (mul_nonneg (hr 4).1 (sub_nonneg.mpr (hr 4).2)) (by norm_num)
    have m2 := mul_le_mul m1 b23
      (mul_nonneg (mul_nonneg (hr 2).1 (hr 3).1) (sub_nonneg.mpr (mul_le_one₀ (hr 2).2 (hr 3).1 (hr 3).2)))
      (by norm_num)
    exact m2.trans (by norm_num)
  push Not at h0 h1
  have hpos (i : Fin 5) : 0 < q i := (hq i).1.lt_of_ne' (h0 i)
  have hlt1 (i : Fin 5) : q i < 1 := (hq i).2.lt_of_ne (h1 i)
  -- Interior optimality: moving (r 0, r 1) to (r 0 * (1 - ε), r 1 / (1 - ε)) preserves H.
  have hbal_zero (r : Fin 5 → ℝ) (hr : ∀ i, 0 < r i ∧ r i < 1)
      (hrmax : ∀ s ∈ K, F s ≤ F r) : r 4 * r 0 ≤ r 2 * r 1 := by
    by_contra! hgt
    let ε : ℝ := min (1 / 2) (min ((1 - r 1) / 2) ((r 4 * r 0 - r 2 * r 1) / (2 * r 4 * r 0)))
    have hε0 : 0 < ε := by
      have h1' : 0 < (1 - r 1) / 2 := by linarith only [(hr 1).2]
      have h2' : 0 < (r 4 * r 0 - r 2 * r 1) / (2 * r 4 * r 0) :=
        div_pos (sub_pos.mpr hgt) (mul_pos (mul_pos (by norm_num) (hr 4).1) (hr 0).1)
      exact lt_min (by norm_num) (lt_min h1' h2')
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_r1 : ε ≤ (1 - r 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hε_gap : ε ≤ (r 4 * r 0 - r 2 * r 1) / (2 * r 4 * r 0) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h1mε : 0 < 1 - ε := by linarith
    let s : Fin 5 → ℝ := ![r 0 * (1 - ε), r 1 / (1 - ε), r 2, r 3, r 4]
    have hsK : s ∈ K := by
      intro i _
      fin_cases i
      · exact ⟨mul_nonneg (hr 0).1.le h1mε.le,
          (mul_le_of_le_one_right (hr 0).1.le (by linarith)).trans (hr 0).2.le⟩
      · refine ⟨div_nonneg (hr 1).1.le h1mε.le, (div_le_one h1mε).mpr ?_⟩
        linarith only [hε_r1, (hr 1).2]
      · exact ⟨(hr 2).1.le, (hr 2).2.le⟩
      · exact ⟨(hr 3).1.le, (hr 3).2.le⟩
      · exact ⟨(hr 4).1.le, (hr 4).2.le⟩
    have hHs : c5H_AAAAA s = c5H_AAAAA r := by
      dsimp only [c5H_AAAAA]
      rw [Fin.prod_univ_five, Fin.prod_univ_five]
      simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [h1mε.ne']
    have hHpos : 0 < c5H_AAAAA r := by
      simp only [c5H_AAAAA, Fin.prod_univ_five]
      exact mul_pos (mul_pos (mul_pos (mul_pos (hr 0).1 (hr 1).1) (hr 2).1) (hr 3).1) (hr 4).1
    have hTdiff : c5T_AAAAA s - c5T_AAAAA r =
        (1 - r 3) * (ε / (1 - ε)) * ((1 - ε) * r 4 * r 0 - r 2 * r 1) := by
      rw [c5T_AAAAA_expand, c5T_AAAAA_expand]
      simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [h1mε.ne']
      ring
    have hterm : 0 < (1 - ε) * r 4 * r 0 - r 2 * r 1 := by
      have hmul := (le_div_iff₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (hr 4).1) (hr 0).1)).mp hε_gap
      linarith only [hmul, sub_pos.mpr hgt]
    have hTlt : c5T_AAAAA r < c5T_AAAAA s := by
      have hpos_d : 0 < (1 - r 3) * (ε / (1 - ε)) * ((1 - ε) * r 4 * r 0 - r 2 * r 1) :=
        mul_pos (mul_pos (sub_pos.mpr (hr 3).2) (div_pos hε0 h1mε)) hterm
      linarith only [hTdiff, hpos_d]
    have hFlt : F r < F s := by
      dsimp [F]; rw [hHs]
      exact mul_lt_mul_of_pos_left hTlt hHpos
    exact hFlt.not_ge (hrmax s hsK)
  have hbal_le (k : Fin 5) : q (k + 4) * q k ≤ q (k + 2) * q (k + 1) := by
    let r : Fin 5 → ℝ := fun i => q (i + k)
    have hr : ∀ i, 0 < r i ∧ r i < 1 := fun i => ⟨hpos _, hlt1 _⟩
    have hrmax : ∀ s ∈ K, F s ≤ F r := by
      intro s hsK
      let s' : Fin 5 → ℝ := fun i => s (i + (-k))
      have hs'K : s' ∈ K := fun i _ => hsK (i + (-k)) (Set.mem_univ _)
      have hFeq : F s' = F s := by
        dsimp [F]
        rw [c5H_shift s (-k), c5T_shift s (-k)]
      have hFr : F r = F q := by dsimp [F]; rw [c5H_shift, c5T_shift]
      rw [← hFeq, hFr]
      exact hmax hs'K
    have h := hbal_zero r hr hrmax
    simpa [r, add_comm] using h
  have h01 : q 4 * q 0 ≤ q 2 * q 1 := by simpa using hbal_le 0
  have h12 : q 0 * q 1 ≤ q 3 * q 2 := by simpa using hbal_le 1
  have h23 : q 1 * q 2 ≤ q 4 * q 3 := by simpa using hbal_le 2
  have h34 : q 2 * q 3 ≤ q 0 * q 4 := by simpa using hbal_le 3
  have h40 : q 3 * q 4 ≤ q 1 * q 0 := by simpa using hbal_le 4
  -- Cyclic chain of inequalities forces all 5 products equal, hence all q i equal!
  have e40 : q 4 * q 0 = q 2 * q 1 := by linarith only [h01, h34, h12, h40, h23]
  have e01 : q 0 * q 1 = q 3 * q 2 := by linarith only [h01, h34, h12, h40, h23]
  have e12 : q 1 * q 2 = q 4 * q 3 := by linarith only [h01, h34, h12, h40, h23]
  have e23 : q 2 * q 3 = q 0 * q 4 := by linarith only [h01, h34, h12, h40, h23]
  have e34 : q 3 * q 4 = q 1 * q 0 := by linarith only [h01, h34, h12, h40, h23]
  have eq14 : q 1 = q 4 := mul_left_cancel₀ (hpos 0).ne' (by linarith only [e01, e23])
  have eq20 : q 2 = q 0 := mul_left_cancel₀ (hpos 1).ne' (by linarith only [e12, e34])
  have eq31 : q 3 = q 1 := mul_left_cancel₀ (hpos 2).ne' (by linarith only [e23, e40])
  have eq42 : q 4 = q 2 := mul_left_cancel₀ (hpos 3).ne' (by linarith only [e34, e01])
  let s : ℝ := q 0
  have hq0 : q 0 = s := rfl
  have hq2 : q 2 = s := eq20
  have hq4 : q 4 = s := eq42.trans eq20
  have hq1 : q 1 = s := eq14.trans hq4
  have hq3 : q 3 = s := eq31.trans hq1
  have hq_prod : c5H_AAAAA q = s ^ 5 := by
    simp [c5H_AAAAA, Fin.prod_univ_five, hq0, hq1, hq2, hq3, hq4]; ring
  dsimp only [F]
  rw [hq_prod, c5T_AAAAA_expand, hq0, hq1, hq2, hq3, hq4]
  have heq : s ^ 5 * ((1 - s) * (1 - s) * (1 - s) * (1 - s) * (1 - s) +
      s * (1 - s) * (1 - s) * (1 - s) * (1 - s) +
      (1 - s) * s * (1 - s) * (1 - s) * (1 - s) +
      (1 - s) * (1 - s) * s * (1 - s) * (1 - s) +
      (1 - s) * (1 - s) * (1 - s) * s * (1 - s) +
      (1 - s) * (1 - s) * (1 - s) * (1 - s) * s +
      s * (1 - s) * s * (1 - s) * (1 - s) +
      (1 - s) * s * (1 - s) * s * (1 - s) +
      (1 - s) * (1 - s) * s * (1 - s) * s +
      s * (1 - s) * (1 - s) * s * (1 - s) +
      (1 - s) * s * (1 - s) * (1 - s) * s) =
      s ^ 5 * (1 - s) ^ 3 * (1 + 3 * s + s ^ 2) := by ring
  rw [heq]
  exact c5_poly_1d_le (hq 0)

lemma c5_aaaao_bound (p0 p1 p2 p3 p4 : ℝ)
    (h0 : p0 ∈ Set.Icc (0 : ℝ) 1) (h1 : p1 ∈ Set.Icc (0 : ℝ) 1)
    (h2 : p2 ∈ Set.Icc (0 : ℝ) 1) (h3 : p3 ∈ Set.Icc (0 : ℝ) 1)
    (h4 : p4 ∈ Set.Icc (0 : ℝ) 1) :
    (p0 * p1 * p2 * p3 * p4) * ((1 - p3) * (1 - p4) * ((1 - p1) + (1 - p0) * p1 * (1 - p2))) ≤ 17 / 1000 := by
  have h3' : p3 * (1 - p3) ≤ 1 / 4 := by linarith only [sq_nonneg (2 * p3 - 1)]
  have h4' : p4 * (1 - p4) ≤ 1 / 4 := by linarith only [sq_nonneg (2 * p4 - 1)]
  have hcore : p0 * p1 * p2 * ((1 - p1) + (1 - p0) * p1 * (1 - p2)) ≤ 1 / 4 := by
    let t : ℝ := p0 * p2
    have ht0 : 0 ≤ t := mul_nonneg h0.1 h2.1
    have ht1 : t ≤ 1 := mul_le_one₀ h0.2 h2.1 h2.2
    let s : ℝ := Real.sqrt t
    have hs0 : 0 ≤ s := Real.sqrt_nonneg t
    have hs1 : s ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht1
    have hss : s ^ 2 = t := Real.sq_sqrt ht0
    have ham : 2 * s ≤ p0 + p2 := by
      have hsq : 0 ≤ (Real.sqrt p0 - Real.sqrt p2) ^ 2 := sq_nonneg _
      have hsm : Real.sqrt p0 * Real.sqrt p2 = s := (Real.sqrt_mul h0.1 p2).symm
      nlinarith only [hsq, hsm, Real.sq_sqrt h0.1, Real.sq_sqrt h2.1]
    have hq02 : (1 - p0) * (1 - p2) ≤ (1 - s) ^ 2 := by
      nlinarith only [ham, hss]
    have hstep1 : p0 * p1 * p2 * ((1 - p1) + (1 - p0) * p1 * (1 - p2)) ≤
        t * p1 * ((1 - p1) + (1 - s) ^ 2 * p1) := by
      have hmul := mul_le_mul_of_nonneg_left hq02 h1.1
      have hadd := mul_le_mul_of_nonneg_left (add_le_add_left hmul (1 - p1)) (mul_nonneg ht0 h1.1)
      linarith only [hadd]
    have hstep2 : t * p1 * ((1 - p1) + (1 - s) ^ 2 * p1) =
        s * (s * p1 * (1 - s * (2 - s) * p1)) := by
      rw [← hss]; ring
    have hstep3 : s * (s * p1 * (1 - s * (2 - s) * p1)) ≤
        (s * (2 - s) * p1) * (1 - s * (2 - s) * p1) := by
      have hpos1 : 0 ≤ s * p1 := mul_nonneg hs0 h1.1
      have hpos2 : 0 ≤ 1 - s * (2 - s) * p1 := by
        have hle1 : s * (2 - s) ≤ 1 := by linarith only [sq_nonneg (s - 1)]
        have hle2 : s * (2 - s) * p1 ≤ 1 :=
          mul_le_one₀ hle1 h1.1 h1.2
        linarith only [hle2]
      have hle : s ≤ 2 - s := by linarith only [hs1]
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle h1.1) hpos2
      have := mul_le_mul_of_nonneg_left hmul hs0
      linarith only [this]
    have hstep4 : (s * (2 - s) * p1) * (1 - s * (2 - s) * p1) ≤ 1 / 4 := by
      linarith only [sq_nonneg (2 * (s * (2 - s) * p1) - 1)]
    exact hstep1.trans ((hstep2 ▸ hstep3).trans hstep4)
  have heq : (p0 * p1 * p2 * p3 * p4) * ((1 - p3) * (1 - p4) * ((1 - p1) + (1 - p0) * p1 * (1 - p2))) =
      (p3 * (1 - p3)) * (p4 * (1 - p4)) * (p0 * p1 * p2 * ((1 - p1) + (1 - p0) * p1 * (1 - p2))) := by ring
  rw [heq]
  have m1 := mul_le_mul h3' h4' (mul_nonneg h4.1 (sub_nonneg.mpr h4.2)) (by norm_num)
  have m2 := mul_le_mul m1 hcore
    (mul_nonneg (mul_nonneg (mul_nonneg h0.1 h1.1) h2.1)
      (add_nonneg (sub_nonneg.mpr h1.2)
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr h0.2) h1.1) (sub_nonneg.mpr h2.2))))
    (by norm_num)
  exact m2.trans (by norm_num)

lemma c5_aaaoo_bound (p0 p1 p2 p3 p4 : ℝ)
    (h0 : p0 ∈ Set.Icc (0 : ℝ) 1) (h1 : p1 ∈ Set.Icc (0 : ℝ) 1)
    (h2 : p2 ∈ Set.Icc (0 : ℝ) 1) (h3 : p3 ∈ Set.Icc (0 : ℝ) 1)
    (h4 : p4 ∈ Set.Icc (0 : ℝ) 1) :
    (p0 * p1 * p2 * p4) * ((1 - p2) * (1 - p3) * (1 - p4) * (1 - p0 * p1)) ≤ 17 / 1000 := by
  have h2' : p2 * (1 - p2) ≤ 1 / 4 := by linarith only [sq_nonneg (2 * p2 - 1)]
  have h4' : p4 * (1 - p4) ≤ 1 / 4 := by linarith only [sq_nonneg (2 * p4 - 1)]
  have h01' : (p0 * p1) * (1 - p0 * p1) ≤ 1 / 4 := by linarith only [sq_nonneg (2 * (p0 * p1) - 1)]
  have heq : (p0 * p1 * p2 * p4) * ((1 - p2) * (1 - p3) * (1 - p4) * (1 - p0 * p1)) =
      (1 - p3) * ((p2 * (1 - p2)) * (p4 * (1 - p4)) * ((p0 * p1) * (1 - p0 * p1))) := by ring
  rw [heq]
  have m1 := mul_le_mul h2' h4' (mul_nonneg h4.1 (sub_nonneg.mpr h4.2)) (by norm_num)
  have m2 := mul_le_mul m1 h01'
    (mul_nonneg (mul_nonneg h0.1 h1.1) (sub_nonneg.mpr (mul_le_one₀ h0.2 h1.1 h1.2))) (by norm_num)
  have m3 := mul_le_of_le_one_left (mul_nonneg
    (mul_nonneg (mul_nonneg h2.1 (sub_nonneg.mpr h2.2)) (mul_nonneg h4.1 (sub_nonneg.mpr h4.2)))
    (mul_nonneg (mul_nonneg h0.1 h1.1) (sub_nonneg.mpr (mul_le_one₀ h0.2 h1.1 h1.2))))
    (sub_le_self _ h3.1)
  exact (m3.trans m2).trans (by norm_num)

lemma c5_aaoao_bound (p0 p1 p2 p3 p4 : ℝ)
    (h0 : p0 ∈ Set.Icc (0 : ℝ) 1) (h1 : p1 ∈ Set.Icc (0 : ℝ) 1)
    (h2 : p2 ∈ Set.Icc (0 : ℝ) 1) (h3 : p3 ∈ Set.Icc (0 : ℝ) 1)
    (h4 : p4 ∈ Set.Icc (0 : ℝ) 1) :
    (p0 * p1 * p2 * p3 * p4) * ((1 - p1) * (1 - p2) * (1 - p3) * (1 - p4)) ≤ 17 / 1000 := by
  have b (x : ℝ) : x * (1 - x) ≤ 1 / 4 := by linarith only [sq_nonneg (2 * x - 1)]
  have heq : (p0 * p1 * p2 * p3 * p4) * ((1 - p1) * (1 - p2) * (1 - p3) * (1 - p4)) =
      p0 * ((p1 * (1 - p1)) * (p2 * (1 - p2)) * (p3 * (1 - p3)) * (p4 * (1 - p4))) := by ring
  rw [heq]
  have m1 := mul_le_mul (b p1) (b p2) (mul_nonneg h2.1 (sub_nonneg.mpr h2.2)) (by norm_num)
  have m2 := mul_le_mul m1 (b p3) (mul_nonneg h3.1 (sub_nonneg.mpr h3.2)) (by norm_num)
  have m3 := mul_le_mul m2 (b p4) (mul_nonneg h4.1 (sub_nonneg.mpr h4.2)) (by norm_num)
  have m0 := mul_le_of_le_one_left
    (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg h1.1 (sub_nonneg.mpr h1.2))
      (mul_nonneg h2.1 (sub_nonneg.mpr h2.2)))
      (mul_nonneg h3.1 (sub_nonneg.mpr h3.2)))
      (mul_nonneg h4.1 (sub_nonneg.mpr h4.2))) h0.2
  exact (m0.trans m3).trans (by norm_num)

/-! ## 2. Classification of pure 5-cycle binary profiles -/

private lemma mono_bool2_cases' (g : Bool → Bool → Bool)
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
  · exact False.elim (by simp [g10, g11] at h10_11)
  · exact .inr (.inr (.inl fun a b => by cases a <;> cases b <;> simp [g00, g01, g10, g11]))
  · exact False.elim (by simp [g01, g11] at h01_11)
  · exact .inr (.inr (.inr (.inl fun a b => by cases a <;> cases b <;> simp [g00, g01, g10, g11])))
  · exact False.elim (by simp [g01, g11] at h01_11)
  · exact .inr (.inr (.inr (.inr (.inr fun a b => by cases a <;> cases b <;> simp [g00, g01, g10, g11]))))
  · exact False.elim (by simp [g00, g01] at h00_01)
  · exact False.elim (by simp [g00, g01] at h00_01)
  · exact False.elim (by simp [g00, g01] at h00_01)
  · exact False.elim (by simp [g00, g01] at h00_01)
  · exact False.elim (by simp [g00, g10] at h00_10)
  · exact False.elim (by simp [g00, g10] at h00_10)
  · exact False.elim (by simp [g10, g11] at h10_11)
  · exact .inr (.inl fun a b => by cases a <;> cases b <;> simp [g00, g01, g10, g11])

private def cEdge5 (i : Fin 5) : Die 5 := ⟨{i, i + 1}, Finset.card_pair (by fin_cases i <;> decide)⟩

private def c5Edges : Finset (Die 5) := Finset.univ.image cEdge5

private def out5 (b : Fin 5 → Bool) : Outcome 5 :=
  fun d => if d = cEdge5 0 then b 0 else if d = cEdge5 1 then b 1
    else if d = cEdge5 2 then b 2 else if d = cEdge5 3 then b 3
    else if d = cEdge5 4 then b 4 else false

private lemma cEdge5_inj : Function.Injective cEdge5 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; have := congrArg Subtype.val h; simp [cEdge5] at this; revert this; decide)

private def gate (isOr : Bool) (a b : Bool) : Bool := if isOr then a || b else a && b

private def h5Gate (p : Fin 5 → ℝ) (o : Fin 5 → Bool) : ℝ :=
  ∑ b : Fin 5 → Bool, (∏ i : Fin 5, if b i then p i else 1 - p i) *
    ∏ i : Fin 5, if gate (o i) (b (i + 4)) (b i) then (1 : ℝ) else 0

private def t5Gate (p : Fin 5 → ℝ) (o : Fin 5 → Bool) : ℝ :=
  ∑ b : Fin 5 → Bool, (∏ i : Fin 5, if b i then p i else 1 - p i) *
    ∏ i : Fin 5, if gate (o i) (b (i + 4)) (b i) then (0 : ℝ) else 1

private lemma gate_shift (p : Fin 5 → ℝ) (o : Fin 5 → Bool) (k : Fin 5) :
    h5Gate (fun i => p (i + k)) (fun i => o (i + k)) = h5Gate p o ∧
    t5Gate (fun i => p (i + k)) (fun i => o (i + k)) = t5Gate p o := by
  let e : (Fin 5 → Bool) ≃ (Fin 5 → Bool) := Equiv.piCongrLeft' (fun _ => Bool) (Equiv.addRight k)
  have hprod (b : Fin 5 → Bool) :
      (∏ i : Fin 5, if b (i + k) then p (i + k) else 1 - p (i + k)) =
      ∏ i : Fin 5, if b i then p i else 1 - p i :=
    Equiv.prod_comp (Equiv.addRight k) (fun i => if b i then p i else 1 - p i)
  have hg (b : Fin 5 → Bool) (f : Bool → ℝ) :
      (∏ i : Fin 5, f (gate (o (i + k)) (b (i + 4 + k)) (b (i + k)))) =
      ∏ i : Fin 5, f (gate (o i) (b (i + 4)) (b i)) := by
    have := Equiv.prod_comp (Equiv.addRight k) (fun i => f (gate (o i) (b (i + 4)) (b i)))
    rw [← this]
    apply Finset.prod_congr rfl; intro i _
    have harg : i + 4 + k = i + k + 4 := by abel
    simp [harg]
  constructor
  · unfold h5Gate
    rw [← Equiv.sum_comp e.symm]
    apply Finset.sum_congr rfl; intro b _
    have he (i : Fin 5) : e.symm b i = b (i + k) := by
      simp [e, Equiv.piCongrLeft'_symm_apply]
    simp_rw [he]
    rw [hprod b, hg b (fun x => if x then 1 else 0)]
  · unfold t5Gate
    rw [← Equiv.sum_comp e.symm]
    apply Finset.sum_congr rfl; intro b _
    have he (i : Fin 5) : e.symm b i = b (i + k) := by
      simp [e, Equiv.piCongrLeft'_symm_apply]
    simp_rw [he]
    rw [hprod b, hg b (fun x => if x then 0 else 1)]

private lemma gate_dual (p : Fin 5 → ℝ) (o : Fin 5 → Bool) :
    h5Gate (fun i => 1 - p i) (fun i => !(o i)) = t5Gate p o ∧
    t5Gate (fun i => 1 - p i) (fun i => !(o i)) = h5Gate p o := by
  let e : (Fin 5 → Bool) ≃ (Fin 5 → Bool) :=
    Equiv.piCongrRight fun _ => ⟨not, not, Bool.not_not, Bool.not_not⟩
  have he (b : Fin 5 → Bool) (i : Fin 5) : e b i = !(b i) := rfl
  have hprob (b : Fin 5 → Bool) :
      (∏ i : Fin 5, if !(b i) then 1 - p i else 1 - (1 - p i)) =
      ∏ i : Fin 5, if b i then p i else 1 - p i := by
    apply Finset.prod_congr rfl; intro i _; cases b i <;> simp
  have hgd (x y z : Bool) : gate (!x) (!y) (!z) = !(gate x y z) := by
    cases x <;> cases y <;> cases z <;> rfl
  constructor
  · unfold h5Gate t5Gate
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl; intro b _
    simp_rw [he]
    rw [hprob b]
    congr 1; apply Finset.prod_congr rfl; intro i _
    rw [hgd]; cases gate (o i) (b (i + 4)) (b i) <;> rfl
  · unfold t5Gate h5Gate
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl; intro b _
    simp_rw [he]
    rw [hprob b]
    congr 1; apply Finset.prod_congr rfl; intro i _
    rw [hgd]; cases gate (o i) (b (i + 4)) (b i) <;> rfl

/-- Evaluate a single bit-vector sum using independence of the 5 Boolean coordinates. -/
private lemma sum_bool5 (F : (Fin 5 → Bool) → ℝ) :
    ∑ b : Fin 5 → Bool, F b =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool,
        F ![b0, b1, b2, b3, b4] := by
  let e : Bool × Bool × Bool × Bool × Bool ≃ (Fin 5 → Bool) :=
    { toFun := fun ⟨b0, b1, b2, b3, b4⟩ => ![b0, b1, b2, b3, b4]
      invFun := fun b => (b 0, b 1, b 2, b 3, b 4)
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun b => funext fun i => by fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e F]
  simp_rw [Fintype.sum_prod_type]
  rfl

private lemma gate_canonical_bound (p : Fin 5 → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (o : Fin 5 → Bool) : h5Gate p o * t5Gate p o ≤ 17 / 1000 := by
  have b_aaaaa (q : Fin 5 → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) :
      h5Gate q ![false, false, false, false, false] *
      t5Gate q ![false, false, false, false, false] ≤ 17 / 1000 := by
    have hH : h5Gate q ![false, false, false, false, false] = c5H_AAAAA q := by
      unfold h5Gate; rw [sum_bool5]
      simp [c5H_AAAAA, Fin.prod_univ_five, Fintype.sum_bool, gate]
    have hT : t5Gate q ![false, false, false, false, false] = c5T_AAAAA q := by
      unfold t5Gate; rw [sum_bool5, c5T_AAAAA_expand]
      simp [Fin.prod_univ_five, Fintype.sum_bool, gate]; ring
    rw [hH, hT]; exact c5_aaaaa_bound q hq
  have b_aaaao (q : Fin 5 → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) :
      h5Gate q ![false, false, false, false, true] *
      t5Gate q ![false, false, false, false, true] ≤ 17 / 1000 := by
    have hH : h5Gate q ![false, false, false, false, true] =
        q 0 * q 1 * q 2 * q 3 * q 4 := by
      unfold h5Gate; rw [sum_bool5]
      simp [Fin.prod_univ_five, Fintype.sum_bool, gate]
    have hT : t5Gate q ![false, false, false, false, true] =
        (1 - q 3) * (1 - q 4) * ((1 - q 1) + (1 - q 0) * q 1 * (1 - q 2)) := by
      unfold t5Gate; rw [sum_bool5]
      simp [Fin.prod_univ_five, Fintype.sum_bool, gate]; ring
    rw [hH, hT]; exact c5_aaaao_bound (q 0) (q 1) (q 2) (q 3) (q 4) (hq 0) (hq 1) (hq 2) (hq 3) (hq 4)
  have b_aaaoo (q : Fin 5 → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) :
      h5Gate q ![false, false, false, true, true] *
      t5Gate q ![false, false, false, true, true] ≤ 17 / 1000 := by
    have hH : h5Gate q ![false, false, false, true, true] =
        q 0 * q 1 * q 2 * q 4 := by
      unfold h5Gate; rw [sum_bool5]
      simp [Fin.prod_univ_five, Fintype.sum_bool, gate]; ring
    have hT : t5Gate q ![false, false, false, true, true] =
        (1 - q 2) * (1 - q 3) * (1 - q 4) * (1 - q 0 * q 1) := by
      unfold t5Gate; rw [sum_bool5]
      simp [Fin.prod_univ_five, Fintype.sum_bool, gate]; ring
    rw [hH, hT]; exact c5_aaaoo_bound (q 0) (q 1) (q 2) (q 3) (q 4) (hq 0) (hq 1) (hq 2) (hq 3) (hq 4)
  have b_aaoao (q : Fin 5 → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) :
      h5Gate q ![false, false, true, false, true] *
      t5Gate q ![false, false, true, false, true] ≤ 17 / 1000 := by
    have hH : h5Gate q ![false, false, true, false, true] =
        q 0 * q 1 * q 2 * q 3 * q 4 := by
      unfold h5Gate; rw [sum_bool5]
      simp [Fin.prod_univ_five, Fintype.sum_bool, gate]
    have hT : t5Gate q ![false, false, true, false, true] =
        (1 - q 1) * (1 - q 2) * (1 - q 3) * (1 - q 4) := by
      unfold t5Gate; rw [sum_bool5]
      simp [Fin.prod_univ_five, Fintype.sum_bool, gate]; ring
    rw [hH, hT]; exact c5_aaoao_bound (q 0) (q 1) (q 2) (q 3) (q 4) (hq 0) (hq 1) (hq 2) (hq 3) (hq 4)
  have hshift (k : Fin 5) (o' : Fin 5 → Bool) (he : ∀ i, o (i + k) = o' i)
      (hb : ∀ q, (∀ i, q i ∈ Set.Icc (0 : ℝ) 1) → h5Gate q o' * t5Gate q o' ≤ 17 / 1000) :
      h5Gate p o * t5Gate p o ≤ 17 / 1000 := by
    have ⟨h1, h2⟩ := gate_shift p o k
    rw [← h1, ← h2, show (fun i => o (i + k)) = o' from funext he]
    exact hb _ (fun i => hp (i + k))
  have hdual (k : Fin 5) (o' : Fin 5 → Bool) (he : ∀ i, (!(o (i + k))) = o' i)
      (hb : ∀ q, (∀ i, q i ∈ Set.Icc (0 : ℝ) 1) → h5Gate q o' * t5Gate q o' ≤ 17 / 1000) :
      h5Gate p o * t5Gate p o ≤ 17 / 1000 := by
    have ⟨h1, h2⟩ := gate_shift p o k
    have ⟨d1, d2⟩ := gate_dual (fun i => p (i + k)) (fun i => o (i + k))
    rw [← h1, ← h2, ← d2, ← d1, mul_comm, show (fun i => !(o (i + k))) = o' from funext he]
    exact hb _ (fun i => ⟨sub_nonneg.mpr (hp (i + k)).2, sub_le_self _ (hp (i + k)).1⟩)
  cases ho0 : o 0 <;> cases ho1 : o 1 <;> cases ho2 : o 2 <;> cases ho3 : o 3 <;> cases ho4 : o 4
  · exact hshift 0 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaaa
  · exact hshift 0 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaao
  · exact hshift 4 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaao
  · exact hshift 0 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaoo
  · exact hshift 3 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaao
  · exact hshift 0 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaoao
  · exact hshift 4 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaoo
  · exact hdual 2 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaoo
  · exact hshift 2 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaao
  · exact hshift 2 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaoao
  · exact hshift 4 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaoao
  · exact hdual 3 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaoao
  · exact hshift 3 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaoo
  · exact hdual 1 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaoao
  · exact hdual 1 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaoo
  · exact hdual 1 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaao
  · exact hshift 1 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaao
  · exact hshift 1 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaoo
  · exact hshift 1 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaoao
  · exact hdual 3 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaoo
  · exact hshift 3 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaoao
  · exact hdual 4 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaoao
  · exact hdual 2 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaoao
  · exact hdual 2 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaao
  · exact hshift 2 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaoo
  · exact hdual 4 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaoo
  · exact hdual 0 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaoao
  · exact hdual 3 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaao
  · exact hdual 0 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaoo
  · exact hdual 4 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaao
  · exact hdual 0 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaao
  · exact hdual 0 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaaa

/-- Any admissible binary 5-player profile supported on the 5 cycle edges satisfies `H * T ≤ 17/1000`. -/
theorem c5_bin_mul_le (q : Die 5 → I) (t : Table 5) (ht : Admissible t)
    (hlive : live q ⊆ c5Edges) :
    headPoly q t * tailPoly q t ≤ 17 / 1000 := by
  obtain ⟨z0, hz0, _⟩ := avg_pos (p := q) (g := fun _ => 1) (by rw [avg_one]; exact zero_lt_one)
  let base (b : Fin 5 → Bool) : Outcome 5 := fun d =>
    if d = cEdge5 0 then b 0 else if d = cEdge5 1 then b 1
    else if d = cEdge5 2 then b 2 else if d = cEdge5 3 then b 3
    else if d = cEdge5 4 then b 4 else z0 d
  have hbase_agree (z : Outcome 5) (hz : 0 < mass q z) :
      base (fun i => z (cEdge5 i)) = z := by
    funext d
    dsimp only [base]
    split_ifs with h0 h1 h2 h3 h4
    · rw [h0]
    · rw [h1]
    · rw [h2]
    · rw [h3]
    · rw [h4]
    · by_contra hne
      have hd : d ∈ live q := difference hz0 hz hne
      have hc := hlive hd
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hc
      fin_cases i
      · exact h0 hi.symm
      · exact h1 hi.symm
      · exact h2 hi.symm
      · exact h3 hi.symm
      · exact h4 hi.symm
  let p : Fin 5 → ℝ := fun i => (q (cEdge5 i) : ℝ)
  have hp (i : Fin 5) : p i ∈ Set.Icc (0 : ℝ) 1 := (q (cEdge5 i)).property
  let patch (i : Fin 5) (a b : Bool) : Outcome 5 := fun d =>
    if d = cEdge5 (i + 4) then a else if d = cEdge5 i then b else z0 d
  let g (i : Fin 5) (a b : Bool) : Bool :=
    decide ((t i fun d => patch i a b d.val : ℝ) = 1)
  have hmem_pair (i : Fin 5) (d : SeenDie 5 i) :
      d.val ∈ c5Edges → d.val = cEdge5 (i + 4) ∨ d.val = cEdge5 i := by
    intro hd
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hd
    have hi : i ∈ (cEdge5 j).val := hj ▸ d.property
    fin_cases i <;> fin_cases j <;> simp [cEdge5] at hi
    all_goals first | (left; exact hj.symm) | (right; exact hj.symm)
  have heval (i : Fin 5) (b : Fin 5 → Bool) :
      (t i fun d => base b d.val : ℝ) = if g i (b (i + 4)) (b i) then 1 else 0 := by
    have heq : (fun d : SeenDie 5 i => base b d.val) =
        (fun d : SeenDie 5 i => patch i (b (i + 4)) (b i) d.val) := by
      funext d
      by_cases hcyc : d.val ∈ c5Edges
      · rcases hmem_pair i d hcyc with h | h
        · rw [h]; fin_cases i <;> simp [base, patch, cEdge5_inj.eq_iff]
        · rw [h]; fin_cases i <;> simp [base, patch, cEdge5_inj.eq_iff]
      · have hn (j : Fin 5) : d.val ≠ cEdge5 j := fun h => hcyc (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
        simp [base, patch, hn]
    rw [heq]
    rcases ht.2 i (fun d => patch i (b (i + 4)) (b i) d.val) with h0 | h1
    · simp [g, h0]
    · simp [g, h1]
  have hmono (i : Fin 5) : ∀ a a' b b' : Bool, (a = true → a' = true) → (b = true → b' = true) →
      g i a b = true → g i a' b' = true := by
    intro a a' b b' ha hb hg
    simp only [g, decide_eq_true_eq] at hg ⊢
    have hm := ht.1 i
    have hle : (t i fun d => patch i a b d.val : ℝ) ≤ (t i fun d => patch i a' b' d.val : ℝ) := by
      apply hm
      intro d
      dsimp only [patch]
      split_ifs
      · cases h : a; exact Bool.false_le _; rw [ha h]
      · cases h : b; exact Bool.false_le _; rw [hb h]
      · exact le_rfl
    exact le_antisymm (t i _).property.2 (hg ▸ hle)
  have hmass_prod (b : Fin 5 → Bool) (z : Outcome 5) (hz : 0 < mass q z)
      (hcb : ∀ i, z (cEdge5 i) = b i) :
      mass q z = ∏ i : Fin 5, if b i then p i else 1 - p i := by
    rw [mass_at]
    have hsub : c5Edges ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_sdiff hsub]
    have hrest : ∏ d ∈ Finset.univ \ c5Edges, prob (q d) (z d) = 1 := by
      apply Finset.prod_eq_one; intro d hd
      have hn : d ∉ live q := fun h => (Finset.mem_sdiff.mp hd).2 (hlive h)
      have hzd : z d = z0 d := Classical.byContradiction fun hne => hn (difference hz0 hz (Ne.symm hne))
      rw [mem_live] at hn; push Not at hn
      rcases (q d).property.1.eq_or_lt with h0 | h0
      · have : z d = false := by
          have := support.mp hz d; cases h : z d <;> simp [h, prob, ← h0] at this ⊢
        simp [this, prob, ← h0]
      · have h1 : (q d : ℝ) = 1 := le_antisymm (q d).property.2 (hn h0)
        have : z d = true := by
          have := support.mp hz d; cases h : z d <;> simp [h, prob, h1] at this ⊢
        simp [this, prob, h1]
    rw [hrest, one_mul, c5Edges, Finset.prod_image (fun i _ j _ h => cEdge5_inj h)]
    apply Finset.prod_congr rfl; intro i _
    rw [hcb i]; cases b i <;> simp [prob, p]
  have hsum_eq (bl : Bool) :
      avg q (fun z => ∏ i : Fin 5, face bl (t i fun d => z d.val)) =
      ∑ b : Fin 5 → Bool, (∏ i : Fin 5, if b i then p i else 1 - p i) *
        ∏ i : Fin 5, face bl (if g i (b (i + 4)) (b i) then (1 : I) else 0) := by
    unfold avg
    have hsplit : ∑ z : Outcome 5, mass q z * ∏ i : Fin 5, face bl (t i fun d => z d.val) =
        ∑ b : Fin 5 → Bool, ∑ z ∈ Finset.univ.filter (fun z : Outcome 5 => (fun i => z (cEdge5 i)) = b),
          mass q z * ∏ i : Fin 5, face bl (t i fun d => z d.val) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun z : Outcome 5 => fun i => z (cEdge5 i))
        (fun _ _ => Finset.mem_univ _)]
    rw [hsplit]
    apply Finset.sum_congr rfl; intro b _
    have hterm : ∑ z ∈ Finset.univ.filter (fun z : Outcome 5 => (fun i => z (cEdge5 i)) = b),
        mass q z * ∏ i : Fin 5, face bl (t i fun d => z d.val) =
        ∑ z ∈ Finset.univ.filter (fun z : Outcome 5 => (fun i => z (cEdge5 i)) = b),
          mass q z * ∏ i : Fin 5, face bl (if g i (b (i + 4)) (b i) then (1 : I) else 0) := by
      apply Finset.sum_congr rfl; intro z hz
      rcases (mass_good q z).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      have hcb : (fun i => z (cEdge5 i)) = b := (Finset.mem_filter.mp hz).2
      have hbz : z = base b := by rw [← hcb]; exact (hbase_agree z hpos).symm
      congr 1; apply Finset.prod_congr rfl; intro i _
      have hev := heval i b
      rw [← hbz] at hev
      cases bl <;> simp only [face, Bool.false_eq_true, ↓reduceIte, hev] <;> split <;> norm_num
    rw [hterm, ← Finset.sum_mul]
    congr 1
    by_cases hex : ∃ z : Outcome 5, 0 < mass q z ∧ (fun i => z (cEdge5 i)) = b
    · obtain ⟨z, hz, hcb⟩ := hex
      rw [Finset.sum_eq_single z]
      · exact hmass_prod b z hz (fun i => congrFun hcb i)
      · intro z' hz' hne
        rcases (mass_good q z').eq_or_lt with h0 | hpos
        · exact h0.symm
        exfalso; apply hne
        have hcb' : (fun i => z' (cEdge5 i)) = b := (Finset.mem_filter.mp hz').2
        rw [← hbase_agree z' hpos, ← hbase_agree z hz, hcb', hcb]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hcb⟩)).elim
    · push Not at hex
      have hzl : ∑ z ∈ Finset.univ.filter (fun z : Outcome 5 => (fun i => z (cEdge5 i)) = b),
          mass q z = 0 :=
        Finset.sum_eq_zero fun z hz =>
          le_antisymm (not_lt.mp fun hpos => hex z hpos (Finset.mem_filter.mp hz).2) (mass_good q z)
      rw [hzl]
      by_contra hne
      have hpos : ∀ i : Fin 5, 0 < (if b i then p i else 1 - p i) := by
        intro i
        have hnn : 0 ≤ (if b i then p i else 1 - p i) := by
          cases b i <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact sub_nonneg.mpr (hp i).2
          · exact (hp i).1
        refine hnn.lt_of_ne' fun h0 => hne ?_
        exact (Finset.prod_eq_zero (Finset.mem_univ i) h0).symm
      have hbm : 0 < mass q (base b) := by
        rw [mass_at, ← Finset.prod_sdiff (Finset.subset_univ c5Edges)]
        have h1 : 0 < ∏ d ∈ Finset.univ \ c5Edges, prob (q d) (base b d) := by
          apply Finset.prod_pos; intro d hd
          have hb_eq : base b d = z0 d := by
            have hnd (j : Fin 5) : d ≠ cEdge5 j := fun h =>
              (Finset.mem_sdiff.mp hd).2 (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
            simp [base, hnd]
          rw [hb_eq]; exact support.mp hz0 d
        have h2 : 0 < ∏ d ∈ c5Edges, prob (q d) (base b d) := by
          rw [c5Edges, Finset.prod_image (fun i _ j _ h => cEdge5_inj h)]
          apply Finset.prod_pos; intro i _
          have hbc : base b (cEdge5 i) = b i := by fin_cases i <;> simp [base, cEdge5_inj.eq_iff]
          rw [hbc]
          have hi := hpos i
          cases hbi : b i <;> simp [hbi, prob, p] at hi ⊢ <;> exact hi
        exact mul_pos h1 h2
      have hbc_all : (fun i => base b (cEdge5 i)) = b :=
        funext fun i => by fin_cases i <;> simp [base, cEdge5_inj.eq_iff]
      exact hex (base b) hbm hbc_all
  have hH_eq : headPoly q t =
      ∑ b : Fin 5 → Bool, (∏ i : Fin 5, if b i then p i else 1 - p i) *
        ∏ i : Fin 5, if g i (b (i + 4)) (b i) then (1 : ℝ) else 0 := by
    have h := hsum_eq true
    have hl : avg q (fun z => ∏ i : Fin 5, face true (t i fun d => z d.val)) = headPoly q t := by
      simp [avg, headPoly, face]
    rw [← hl, h]
    apply Finset.sum_congr rfl; intro b _; congr 1
    apply Finset.prod_congr rfl; intro i _; simp [face]; split <;> norm_num
  have hT_eq : tailPoly q t =
      ∑ b : Fin 5 → Bool, (∏ i : Fin 5, if b i then p i else 1 - p i) *
        ∏ i : Fin 5, if g i (b (i + 4)) (b i) then (0 : ℝ) else 1 := by
    have h := hsum_eq false
    have hl : avg q (fun z => ∏ i : Fin 5, face false (t i fun d => z d.val)) = tailPoly q t := by
      simp [avg, tailPoly, face]
    rw [← hl, h]
    apply Finset.sum_congr rfl; intro b _; congr 1
    apply Finset.prod_congr rfl; intro i _; simp [face]; split <;> norm_num
  -- Helper: bound H * T ≤ 1/64 if player k ignores one of its two cycle dice (uses 3 independent players!).
  have hdrop_bound (k : Fin 5) (c : Fin 5) (hc : c = k + 4 ∨ c = k)
      (hign : ∀ a a' b b' : Bool, (if c = k + 4 then b = b' else a = a') → g k a b = g k a' b') :
      headPoly q t * tailPoly q t ≤ 17 / 1000 := by
    -- Pick 3 players {k, k1, k2} whose read dice sets are pairwise disjoint.
    let k1 : Fin 5 := if c = k then k + 1 else k + 2
    let k2 : Fin 5 := if c = k then k + 3 else k + 4
    let rprob (i : Fin 5) (b : Fin 5 → Bool) : ℝ := if b i then p i else 1 - p i
    let fH (i : Fin 5) (b : Fin 5 → Bool) : ℝ := if g i (b (i + 4)) (b i) then 1 else 0
    let fT (i : Fin 5) (b : Fin 5 → Bool) : ℝ := if g i (b (i + 4)) (b i) then 0 else 1
    have hf_sub (f : Fin 5 → (Fin 5 → Bool) → ℝ)
        (hf0 : ∀ i b, 0 ≤ f i b) (hf1 : ∀ i b, f i b ≤ 1) (b : Fin 5 → Bool) :
        ∏ i : Fin 5, f i b ≤ f k b * f k1 b * f k2 b := by
      have hne01 : k ≠ k1 := by
        rcases hc with hc4 | hck
        · have hne : c ≠ k := by rw [hc4]; fin_cases k <;> decide
          dsimp only [k1]; rw [if_neg hne]; fin_cases k <;> decide
        · dsimp only [k1]; rw [if_pos hck]; fin_cases k <;> decide
      have hne02 : k ≠ k2 := by
        rcases hc with hc4 | hck
        · have hne : c ≠ k := by rw [hc4]; fin_cases k <;> decide
          dsimp only [k2]; rw [if_neg hne]; fin_cases k <;> decide
        · dsimp only [k2]; rw [if_pos hck]; fin_cases k <;> decide
      have hne12 : k1 ≠ k2 := by
        rcases hc with hc4 | hck
        · have hne : c ≠ k := by rw [hc4]; fin_cases k <;> decide
          dsimp only [k1, k2]; rw [if_neg hne, if_neg hne]; fin_cases k <;> decide
        · dsimp only [k1, k2]; rw [if_pos hck, if_pos hck]; fin_cases k <;> decide
      have hsub : ({k, k1, k2} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_sdiff hsub]
      have h1 : ∏ i ∈ Finset.univ \ {k, k1, k2}, f i b ≤ 1 :=
        Finset.prod_le_one (fun i _ => hf0 i b) (fun i _ => hf1 i b)
      have h2 : 0 ≤ ∏ i ∈ ({k, k1, k2} : Finset (Fin 5)), f i b :=
        Finset.prod_nonneg fun i _ => hf0 i b
      calc
        (∏ i ∈ Finset.univ \ {k, k1, k2}, f i b) * ∏ i ∈ ({k, k1, k2} : Finset (Fin 5)), f i b
          ≤ 1 * ∏ i ∈ ({k, k1, k2} : Finset (Fin 5)), f i b := mul_le_mul_of_nonneg_right h1 h2
        _ = f k b * f k1 b * f k2 b := by
          rw [one_mul, Finset.prod_insert (by simp [hne01, hne02]), Finset.prod_pair hne12, mul_assoc]
    let d_k : Fin 5 := if c = k then k + 4 else k
    let d_1a : Fin 5 := k1 + 4
    let d_1b : Fin 5 := k1
    let d_2a : Fin 5 := k2 + 4
    let d_2b : Fin 5 := k2
    let m0 (bl : Bool) : ℝ := ∑ x : Bool, (if x then p d_k else 1 - p d_k) *
      (if bl then (if g k x x then (1 : ℝ) else 0) else (if g k x x then 0 else 1))
    let m1 (bl : Bool) : ℝ := ∑ x : Bool, ∑ y : Bool,
      (if x then p d_1a else 1 - p d_1a) * (if y then p d_1b else 1 - p d_1b) *
      (if bl then (if g k1 x y then (1 : ℝ) else 0) else (if g k1 x y then 0 else 1))
    let m2 (bl : Bool) : ℝ := ∑ x : Bool, ∑ y : Bool,
      (if x then p d_2a else 1 - p d_2a) * (if y then p d_2b else 1 - p d_2b) *
      (if bl then (if g k2 x y then (1 : ℝ) else 0) else (if g k2 x y then 0 else 1))
    have hbound_col (bl : Bool) (f : Fin 5 → (Fin 5 → Bool) → ℝ)
        (hf_eq : ∀ i b, f i b = if bl then (if g i (b (i + 4)) (b i) then 1 else 0)
          else (if g i (b (i + 4)) (b i) then 0 else 1))
        (hf0 : ∀ i b, 0 ≤ f i b) (hf1 : ∀ i b, f i b ≤ 1) :
        ∑ b : Fin 5 → Bool, (∏ i : Fin 5, rprob i b) * ∏ i : Fin 5, f i b ≤
          m0 bl * m1 bl * m2 bl := by
      have hle : ∑ b : Fin 5 → Bool, (∏ i : Fin 5, rprob i b) * ∏ i : Fin 5, f i b ≤
          ∑ b : Fin 5 → Bool, (∏ i : Fin 5, rprob i b) * (f k b * f k1 b * f k2 b) :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hf_sub f hf0 hf1 b)
          (Finset.prod_nonneg fun i _ => by
            dsimp [rprob]; cases b i
            · exact sub_nonneg.mpr (hp i).2
            · exact (hp i).1)
      refine hle.trans_eq ?_
      have hgk_eq (b : Fin 5 → Bool) : g k (b (k + 4)) (b k) = g k (b d_k) (b d_k) := by
        apply hign
        by_cases hck : c = k
        · simp [hck, d_k, show ¬ (k = k + 4) by fin_cases k <;> decide]
        · have hc4 : c = k + 4 := hc.resolve_right hck
          simp [hc4, d_k, show ¬ (k = k + 4) by fin_cases k <;> decide]
      let e : Fin 5 → Fin 5 := ![d_k, d_1a, d_1b, d_2a, d_2b]
      have he_inj : Function.Injective e := by
        have hpair : ∀ x y : Fin 5, e x = e y → x = y := by
          rcases hc with hc4 | hck
          · have hck_ne : c ≠ k := by rw [hc4]; fin_cases k <;> decide
            dsimp only [e, d_k, d_1a, d_1b, d_2a, d_2b, k1, k2]
            rw [if_neg hck_ne, if_neg hck_ne, if_neg hck_ne]
            fin_cases k <;> intro x y hxy <;> fin_cases x <;> fin_cases y
            all_goals first | rfl | (exfalso; exact (by decide : _ ≠ _) hxy)
          · dsimp only [e, d_k, d_1a, d_1b, d_2a, d_2b, k1, k2]
            rw [if_pos hck, if_pos hck, if_pos hck]
            fin_cases k <;> intro x y hxy <;> fin_cases x <;> fin_cases y
            all_goals first | rfl | (exfalso; exact (by decide : _ ≠ _) hxy)
        exact hpair
      let perm : Fin 5 ≃ Fin 5 := Equiv.ofBijective e (Finite.injective_iff_bijective.mp he_inj)
      let eqv : (Fin 5 → Bool) ≃ (Fin 5 → Bool) := Equiv.piCongrLeft' (fun _ => Bool) perm
      rw [← Equiv.sum_comp eqv]
      have hv (b : Fin 5 → Bool) (j : Fin 5) : eqv b (e j) = b j := by
        change b (perm.symm (perm j)) = b j
        rw [Equiv.symm_apply_apply]
      have hrew (b : Fin 5 → Bool) :
          (∏ i : Fin 5, rprob i (eqv b)) * (f k (eqv b) * f k1 (eqv b) * f k2 (eqv b)) =
          ((if b 0 then p d_k else 1 - p d_k) *
            (if bl then (if g k (b 0) (b 0) then (1 : ℝ) else 0) else (if g k (b 0) (b 0) then 0 else 1))) *
          (((if b 1 then p d_1a else 1 - p d_1a) * (if b 2 then p d_1b else 1 - p d_1b)) *
            (if bl then (if g k1 (b 1) (b 2) then (1 : ℝ) else 0) else (if g k1 (b 1) (b 2) then 0 else 1))) *
          (((if b 3 then p d_2a else 1 - p d_2a) * (if b 4 then p d_2b else 1 - p d_2b)) *
            (if bl then (if g k2 (b 3) (b 4) then (1 : ℝ) else 0) else (if g k2 (b 3) (b 4) then 0 else 1))) := by
        have hpr : ∏ i : Fin 5, rprob i (eqv b) = ∏ j : Fin 5, rprob (e j) (eqv b) :=
          (Equiv.prod_comp perm (fun i => rprob i (eqv b))).symm
        rw [hpr, Fin.prod_univ_five, hf_eq k, hf_eq k1, hf_eq k2, hgk_eq]
        dsimp only [rprob]
        have h0' : eqv b d_k = b 0 := hv b 0
        have h1' : eqv b d_1a = b 1 := hv b 1
        have h2' : eqv b d_1b = b 2 := hv b 2
        have h3' : eqv b d_2a = b 3 := hv b 3
        have h4' : eqv b d_2b = b 4 := hv b 4
        have h1a : eqv b (k1 + 4) = b 1 := h1'
        have h1b : eqv b k1 = b 2 := h2'
        have h2a : eqv b (k2 + 4) = b 3 := h3'
        have h2b : eqv b k2 = b 4 := h4'
        change ((if eqv b d_k then p d_k else 1 - p d_k) *
          (if eqv b d_1a then p d_1a else 1 - p d_1a) *
          (if eqv b d_1b then p d_1b else 1 - p d_1b) *
          (if eqv b d_2a then p d_2a else 1 - p d_2a) *
          (if eqv b d_2b then p d_2b else 1 - p d_2b)) *
          ((if bl then (if g k (eqv b d_k) (eqv b d_k) then (1 : ℝ) else 0)
            else (if g k (eqv b d_k) (eqv b d_k) then 0 else 1)) *
          (if bl then (if g k1 (eqv b (k1 + 4)) (eqv b k1) then (1 : ℝ) else 0)
            else (if g k1 (eqv b (k1 + 4)) (eqv b k1) then 0 else 1)) *
          (if bl then (if g k2 (eqv b (k2 + 4)) (eqv b k2) then (1 : ℝ) else 0)
            else (if g k2 (eqv b (k2 + 4)) (eqv b k2) then 0 else 1))) = _
        rw [h0', h1', h2', h3', h4']
        ring
      simp_rw [hrew]
      rw [sum_bool5]
      have hfactor (a0 : Bool → ℝ) (a1 : Bool → Bool → ℝ) (a2 : Bool → Bool → ℝ) :
          (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool,
            a0 b0 * a1 b1 b2 * a2 b3 b4) =
          (∑ b0 : Bool, a0 b0) * (∑ b1 : Bool, ∑ b2 : Bool, a1 b1 b2) * (∑ b3 : Bool, ∑ b4 : Bool, a2 b3 b4) := by
        symm
        calc ((∑ b0 : Bool, a0 b0) * (∑ b1 : Bool, ∑ b2 : Bool, a1 b1 b2)) * (∑ b3 : Bool, ∑ b4 : Bool, a2 b3 b4)
            = (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, a0 b0 * a1 b1 b2) * (∑ b3 : Bool, ∑ b4 : Bool, a2 b3 b4) := by
                congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b0 _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b1 _ => ?_
                rw [Finset.mul_sum]
          _ = ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool,
                a0 b0 * a1 b1 b2 * a2 b3 b4 := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b0 _ => ?_
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b1 _ => ?_
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b2 _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b3 _ => ?_
                rw [Finset.mul_sum]
      exact hfactor
        (fun x => (if x then p d_k else 1 - p d_k) *
          (if bl then (if g k x x then (1 : ℝ) else 0) else (if g k x x then 0 else 1)))
        (fun x y => ((if x then p d_1a else 1 - p d_1a) * (if y then p d_1b else 1 - p d_1b)) *
          (if bl then (if g k1 x y then (1 : ℝ) else 0) else (if g k1 x y then 0 else 1)))
        (fun x y => ((if x then p d_2a else 1 - p d_2a) * (if y then p d_2b else 1 - p d_2b)) *
          (if bl then (if g k2 x y then (1 : ℝ) else 0) else (if g k2 x y then 0 else 1)))
    have hm0_sum : m0 true + m0 false = 1 := by
      dsimp only [m0]; rw [Fintype.sum_bool, Fintype.sum_bool]
      cases g k true true <;> cases g k false false <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
    have hm1_sum : m1 true + m1 false = 1 := by
      dsimp only [m1]; simp_rw [Fintype.sum_bool]
      cases g k1 true true <;> cases g k1 true false <;> cases g k1 false true <;> cases g k1 false false <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
    have hm2_sum : m2 true + m2 false = 1 := by
      dsimp only [m2]; simp_rw [Fintype.sum_bool]
      cases g k2 true true <;> cases g k2 true false <;> cases g k2 false true <;> cases g k2 false false <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
    have hprob_nn (i : Fin 5) (x : Bool) : 0 ≤ (if x then p i else 1 - p i) := by
      cases x
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact sub_nonneg.mpr (hp i).2
      · simp only [↓reduceIte]; exact (hp i).1
    have hm_nn (bl : Bool) : 0 ≤ m0 bl ∧ 0 ≤ m1 bl ∧ 0 ≤ m2 bl := by
      refine ⟨Finset.sum_nonneg fun x _ => mul_nonneg (hprob_nn d_k x) (by split_ifs <;> norm_num),
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
          mul_nonneg (mul_nonneg (hprob_nn d_1a x) (hprob_nn d_1b y)) (by split_ifs <;> norm_num),
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
          mul_nonneg (mul_nonneg (hprob_nn d_2a x) (hprob_nn d_2b y)) (by split_ifs <;> norm_num)⟩
    have hHbd := hbound_col true fH (fun i b => rfl) (fun i b => by dsimp [fH]; split <;> norm_num) (fun i b => by dsimp [fH]; split <;> norm_num)
    have hTbd := hbound_col false fT (fun i b => rfl) (fun i b => by dsimp [fT]; split <;> norm_num) (fun i b => by dsimp [fT]; split <;> norm_num)
    rw [hH_eq, hT_eq]
    have hmul := mul_le_mul hHbd hTbd
      (Finset.sum_nonneg fun b _ => mul_nonneg
        (Finset.prod_nonneg fun i _ => hprob_nn i (b i))
        (Finset.prod_nonneg fun i _ => by dsimp only [fT]; split_ifs <;> norm_num))
      (mul_nonneg (mul_nonneg (hm_nn true).1 (hm_nn true).2.1) (hm_nn true).2.2)
    have hprod_le : (m0 true * m1 true * m2 true) * (m0 false * m1 false * m2 false) ≤ 1 / 64 := by
      have amgm {x y : ℝ} (hs : x + y = 1) : x * y ≤ 1 / 4 := by
        nlinarith only [sq_nonneg (x - y), hs]
      have p0 : m0 true * m0 false ≤ 1 / 4 := amgm hm0_sum
      have p1 : m1 true * m1 false ≤ 1 / 4 := amgm hm1_sum
      have p2 : m2 true * m2 false ≤ 1 / 4 := amgm hm2_sum
      have hreg : (m0 true * m1 true * m2 true) * (m0 false * m1 false * m2 false) =
          (m0 true * m0 false) * (m1 true * m1 false) * (m2 true * m2 false) := by ring
      rw [hreg]
      have a1 := mul_le_mul p0 p1 (mul_nonneg (hm_nn true).2.1 (hm_nn false).2.1) (by norm_num)
      have a2 := mul_le_mul a1 p2 (mul_nonneg (hm_nn true).2.2 (hm_nn false).2.2) (by norm_num)
      linarith only [a2]
    exact (hmul.trans hprod_le).trans (by norm_num)
  by_cases hconst : ∃ k : Fin 5, (∀ a b, g k a b = false) ∨ (∀ a b, g k a b = true)
  · obtain ⟨k, hkf | hkt⟩ := hconst
    · have hHz : headPoly q t = 0 := by
        rw [hH_eq]; apply Finset.sum_eq_zero; intro b _
        rw [show (∏ i : Fin 5, if g i (b (i + 4)) (b i) = true then (1 : ℝ) else 0) = 0 from
          Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hkf]), mul_zero]
      rw [hHz, zero_mul]; norm_num
    · have hTz : tailPoly q t = 0 := by
        rw [hT_eq]; apply Finset.sum_eq_zero; intro b _
        rw [show (∏ i : Fin 5, if g i (b (i + 4)) (b i) = true then (0 : ℝ) else 1) = 0 from
          Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hkt]), mul_zero]
      rw [hTz, mul_zero]; norm_num
  by_cases hdep : ∃ k : Fin 5, (∀ a b, g k a b = a) ∨ (∀ a b, g k a b = b)
  · obtain ⟨k, hka | hkb⟩ := hdep
    · exact hdrop_bound k k (.inr rfl) (fun a a' b b' h => by
        have hne : k ≠ k + 4 := by fin_cases k <;> decide
        rw [if_neg hne] at h; rw [hka, hka, h])
    · exact hdrop_bound k (k + 4) (.inl rfl) (fun a a' b b' h => by
        rw [if_pos rfl] at h; rw [hkb, hkb, h])
  push Not at hconst hdep
  have hAO (i : Fin 5) : ∃ oi : Bool, ∀ a b, g i a b = gate oi a b := by
    rcases mono_bool2_cases' (g i) (hmono i) with h | h | h | h | h | h
    · obtain ⟨a, b, hab⟩ := (hconst i).1; exact (hab (h a b)).elim
    · obtain ⟨a, b, hab⟩ := (hconst i).2; exact (hab (h a b)).elim
    · obtain ⟨a, b, hab⟩ := (hdep i).1; exact (hab (h a b)).elim
    · obtain ⟨a, b, hab⟩ := (hdep i).2; exact (hab (h a b)).elim
    · exact ⟨false, fun a b => by simp [gate, h]⟩
    · exact ⟨true, fun a b => by simp [gate, h]⟩
  choose o ho using hAO
  have hHeq : headPoly q t = h5Gate p o := by
    rw [hH_eq]; unfold h5Gate
    apply Finset.sum_congr rfl; intro b _; congr 1
    apply Finset.prod_congr rfl; intro i _; rw [ho i]
  have hTeq : tailPoly q t = t5Gate p o := by
    rw [hT_eq]; unfold t5Gate
    apply Finset.sum_congr rfl; intro b _; congr 1
    apply Finset.prod_congr rfl; intro i _; rw [ho i]
  rw [hHeq, hTeq]
  exact gate_canonical_bound p hp o

/-! ## 3. General-n reduction from any induced `C_5` to `c5_bin_mul_le` -/

theorem c5_col_mul_le {n : ℕ} (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hc5 : IsC5 p S) :
    col p t S true * col p t S false ≤ 17 / 1000 := by
  classical
  obtain ⟨e, he_inj, hSeq, hadj⟩ := hc5
  let mapD : Die 5 → Die n := fun d =>
    ⟨d.val.image e, by rw [Finset.card_image_of_injective _ he_inj, d.property]⟩
  have mapD_inj : Function.Injective mapD := fun d d' h =>
    Subtype.ext (Finset.image_injective he_inj (congrArg Subtype.val h))
  let cycN (i : Fin 5) : Die n := mapD (cEdge5 i)
  have cycN_inj : Function.Injective cycN := mapD_inj.comp cEdge5_inj
  have cycN_live (i : Fin 5) : cycN i ∈ live p := by
    have h1 : Adj p (e i) (e (i + 1)) := (hadj i (i + 1)).mpr (.inl rfl)
    obtain ⟨d, hd, hi1, hi2, _⟩ := h1
    have hdeq : d = cycN i := Subtype.ext (by
      rw [die_pair_eq hi1 hi2 (fun h => by
        have hi_eq := he_inj h
        revert hi_eq; fin_cases i <;> decide)]
      simp [cycN, mapD, cEdge5])
    rwa [← hdeq]
  have live_in_S_eq (d : Die n) (hd : d ∈ live p) (i : Fin 5) (hi : e i ∈ d.val) :
      d = cycN (i + 4) ∨ d = cycN i ∨ (∀ j : Fin 5, e j ∈ d.val → j = i) := by
    by_cases hother : ∃ j : Fin 5, j ≠ i ∧ e j ∈ d.val
    · obtain ⟨j, hji, hj⟩ := hother
      have hne : e i ≠ e j := fun h => hji (he_inj h.symm)
      have ha : Adj p (e i) (e j) := ⟨d, hd, hi, hj, hne⟩
      rcases (hadj i j).mp ha with hj_eq | hi_eq
      · right; left
        have hd_eq : d = cycN i := Subtype.ext (by
          rw [die_pair_eq hi hj hne, hj_eq]; simp [cycN, mapD, cEdge5])
        exact hd_eq
      · left
        have hj_eq : j = i + 4 := by revert hi_eq; fin_cases i <;> fin_cases j <;> decide
        have hcyc_eq : (cycN j).val = {e j, e (j + 1)} := by simp [cycN, mapD, cEdge5]
        have hd_eq : d = cycN j := Subtype.ext (by rw [die_pair_eq hj hi hne.symm, hcyc_eq, ← hi_eq])
        exact hd_eq.trans (congrArg cycN hj_eq)
    · push Not at hother
      exact .inr (.inr fun j hj => by_contra fun hne => hother j hne hj)
  let patch5 (z : Outcome 5) (w : Outcome n) : Outcome n := fun d =>
    if d = cycN 0 then z (cEdge5 0)
    else if d = cycN 1 then z (cEdge5 1)
    else if d = cycN 2 then z (cEdge5 2)
    else if d = cycN 3 then z (cEdge5 3)
    else if d = cycN 4 then z (cEdge5 4)
    else w d
  let p5 : Die 5 → I := fun d => p (mapD d)
  let F : Local 5 := fun i z => avg p (fun w => (t (e i) (fun d => patch5 z w d.val) : ℝ))
  have hF_valid : Valid F := by
    refine ⟨?_, ?_⟩
    · intro i z
      exact ⟨avg_nonneg (fun _ => (t (e i) _).property.1) p,
        (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (t (e i) _).property.2 (mass_good p w)).trans_eq
          (by simpa [avg] using avg_one p)⟩
    · intro i z u hzu
      unfold F avg
      apply Finset.sum_congr rfl; intro w _
      congr 1; apply congrArg (fun x : I => (x : ℝ)); apply congrArg (t (e i))
      funext d
      dsimp only [patch5]
      split_ifs with h0 h1 h2 h3 h4
      · congr 1; exact hzu (cEdge5 0) (by
          have : e i ∈ (cycN 0).val := h0 ▸ d.property
          simpa [cycN, mapD, he_inj.eq_iff] using this)
      · congr 1; exact hzu (cEdge5 1) (by
          have : e i ∈ (cycN 1).val := h1 ▸ d.property
          simpa [cycN, mapD, he_inj.eq_iff] using this)
      · congr 1; exact hzu (cEdge5 2) (by
          have : e i ∈ (cycN 2).val := h2 ▸ d.property
          simpa [cycN, mapD, he_inj.eq_iff] using this)
      · congr 1; exact hzu (cEdge5 3) (by
          have : e i ∈ (cycN 3).val := h3 ▸ d.property
          simpa [cycN, mapD, he_inj.eq_iff] using this)
      · congr 1; exact hzu (cEdge5 4) (by
          have : e i ∈ (cycN 4).val := h4 ▸ d.property
          simpa [cycN, mapD, he_inj.eq_iff] using this)
      · rfl
  have hF_on : ∀ i z y, (∀ d ∈ c5Edges, z d = y d) → F i z = F i y := by
    intro i z y hzy
    unfold F avg
    apply Finset.sum_congr rfl; intro w _
    congr 1; apply congrArg (fun x : I => (x : ℝ)); apply congrArg (t (e i))
    funext d
    dsimp only [patch5]
    split_ifs <;> try rfl
    all_goals exact hzy _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hc5_cov : BinaryReduction.Sparse.Covers c5Edges := fun i =>
    ⟨cEdge5 i, Finset.mem_image_of_mem _ (Finset.mem_univ i), by simp [cEdge5]⟩
  obtain ⟨q5, t5, ht5, hq5_live, hH5, hT5⟩ :=
    BinaryReduction.Sparse.binary p5 hF_valid hc5_cov (fun i z y hzy _ => hF_on i z y hzy)
  -- Show col p t S bl = allProb p5 (face bl F) via pinning the 5 cycle dice and independence!
  have pin_ign {g : Outcome n → ℝ} {d : Die n}
      (hg : ∀ x y, (∀ q ≠ d, x q = y q) → g x = g y) (q : Die n → I) (s : Bool) :
      avg (pin q d s) g = avg q g := by
    unfold avg
    rw [← finite_integral _ g, ← finite_integral _ g]
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall fun u => hg _ _ fun x hx => ?_
    simp only [bits, pin, Function.update_of_ne hx]
  have patch5_indep (z : Outcome 5) (bl : Bool) :
      avg p (fun w => ∏ i : Fin 5, face bl (t (e i) (fun d => patch5 z w d.val))) =
      ∏ i : Fin 5, avg p (fun w => face bl (t (e i) (fun d => patch5 z w d.val))) := by
    have hread (i : Fin 5) (w u : Outcome n)
        (hwu : ∀ d : Die n, e i ∈ d.val → (∀ j : Fin 5, d ≠ cycN j) → w d = u d) :
        face bl (t (e i) (fun d => patch5 z w d.val)) =
        face bl (t (e i) (fun d => patch5 z u d.val)) := by
      congr 1; congr 1; funext d
      dsimp only [patch5]
      by_cases h0 : d.val = cycN 0; · simp [h0]
      by_cases h1 : d.val = cycN 1; · simp [h1]
      by_cases h2 : d.val = cycN 2; · simp [h2]
      by_cases h3 : d.val = cycN 3; · simp [h3]
      by_cases h4 : d.val = cycN 4; · simp [h4]
      simp [h0, h1, h2, h3, h4, hwu d.val d.property (fun j => by fin_cases j <;> assumption)]
    have hrec : ∀ (m : ℕ) (q : Die n → I), (live q).card = m → live q ⊆ live p →
        avg q (fun w => ∏ i : Fin 5, face bl (t (e i) (fun d => patch5 z w d.val))) =
        ∏ i : Fin 5, avg q (fun w => face bl (t (e i) (fun d => patch5 z w d.val))) := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro q hqm hqp
        by_cases hl : live q = ∅
        · obtain ⟨w, hw⟩ := pure_law hl; simp only [hw]
        obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hl
        have hpin_sub (s : Bool) : live (pin q d s) ⊆ live p := fun x hx =>
          hqp (by
            by_cases hxd : x = d
            · subst x; cases s <;> simp [pin, mem_live] at hx
            · simpa [pin, mem_live, Function.update_of_ne hxd] using hx)
        have hIH (s : Bool) := ih (live (pin q d s)).card (hqm ▸ pin_live hd s) (pin q d s) rfl (hpin_sub s)
        rw [avg_split q d, hIH false, hIH true]
        by_cases hcyc : ∃ j : Fin 5, d = cycN j
        · obtain ⟨j, rfl⟩ := hcyc
          have hign (i : Fin 5) (s : Bool) :
              avg (pin q (cycN j) s) (fun w => face bl (t (e i) (fun x => patch5 z w x.val))) =
              avg q (fun w => face bl (t (e i) (fun x => patch5 z w x.val))) :=
            pin_ign (fun x y hxy => hread i x y fun x' _ hno => hxy x' (hno j)) q s
          simp only [hign]; ring
        · push Not at hcyc
          by_cases hhit : ∃ i : Fin 5, e i ∈ d.val
          · obtain ⟨i₀, hi₀⟩ := hhit
            have honly : ∀ j : Fin 5, e j ∈ d.val → j = i₀ := by
              rcases live_in_S_eq d (hqp hd) i₀ hi₀ with h | h | h
              · exact (hcyc (i₀ + 4) h).elim
              · exact (hcyc i₀ h).elim
              · exact h
            have hother (j : Fin 5) (hj : j ≠ i₀) (s : Bool) :
                avg (pin q d s) (fun w => face bl (t (e j) (fun x => patch5 z w x.val))) =
                avg q (fun w => face bl (t (e j) (fun x => patch5 z w x.val))) :=
              pin_ign (fun x y hxy => hread j x y fun x' hx' _ =>
                hxy x' fun heq => hj (honly j (by rw [← heq]; exact hx'))) q s
            have hprod (s : Bool) :
                ∏ i : Fin 5, avg (pin q d s) (fun w => face bl (t (e i) (fun x => patch5 z w x.val))) =
                avg (pin q d s) (fun w => face bl (t (e i₀) (fun x => patch5 z w x.val))) *
                ∏ j ∈ Finset.univ.erase i₀, avg q (fun w => face bl (t (e j) (fun x => patch5 z w x.val))) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
              congr 1
              exact Finset.prod_congr rfl fun j hj => hother j (Finset.mem_erase.mp hj).1 s
            rw [hprod false, hprod true,
              ← Finset.mul_prod_erase Finset.univ (fun i => avg q _) (Finset.mem_univ i₀),
              avg_split q d (fun w => face bl (t (e i₀) (fun x => patch5 z w x.val)))]
            ring
          · push Not at hhit
            have hign (i : Fin 5) (s : Bool) :
                avg (pin q d s) (fun w => face bl (t (e i) (fun x => patch5 z w x.val))) =
                avg q (fun w => face bl (t (e i) (fun x => patch5 z w x.val))) :=
              pin_ign (fun x y hxy => hread i x y fun x' hx' _ =>
                hxy x' fun heq => hhit i (by rw [← heq]; exact hx')) q s
            simp only [hign]; ring
    exact hrec (live p).card p rfl Finset.Subset.rfl
  have hcol_eq (bl : Bool) :
      col p t S bl = avg p5 (fun z => ∏ i : Fin 5, face bl (⟨F i z, hF_valid.bound i z⟩ : I)) := by
    have hface_avg (i : Fin 5) (z : Outcome 5) :
        avg p (fun w => face bl (t (e i) (fun d => patch5 z w d.val))) =
        face bl (⟨F i z, hF_valid.bound i z⟩ : I) := by
      cases bl
      · simp only [face, Bool.false_eq_true, ↓reduceIte, F, avg]
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
        rw [show ∑ w, mass p w = 1 by simpa [avg] using avg_one p]
      · simp only [face, ↓reduceIte, F]
    let pin5 (b : Fin 5 → Bool) : Die n → I :=
      pin (pin (pin (pin (pin p (cycN 0) (b 0)) (cycN 1) (b 1)) (cycN 2) (b 2)) (cycN 3) (b 3)) (cycN 4) (b 4)
    have hval_b (b : Fin 5 → Bool) :
        avg (pin5 b) (unanimous t S bl) =
        avg p (fun w => ∏ i : Fin 5, face bl (t (e i) (fun d => patch5 (out5 b) w d.val))) := by
      have h1 : avg (pin5 b) (unanimous t S bl) =
          avg (pin5 b) (fun w => ∏ i : Fin 5, face bl (t (e i) (fun d => patch5 (out5 b) w d.val))) := by
        unfold avg; apply Finset.sum_congr rfl; intro w _
        rcases (mass_good _ w).eq_or_lt with hz | hz
        · rw [← hz, zero_mul, zero_mul]
        have hwb (j : Fin 5) : w (cycN j) = b j := by
          have hh := support.mp hz (cycN j)
          have hne (u v : Fin 5) (huv : u ≠ v) : cycN u ≠ cycN v := fun h => huv (cycN_inj h)
          have hpin_at (k : Fin 5) : pin5 b (cycN k) = if b k then 1 else 0 := by
            have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
            rcases hk with rfl | rfl | rfl | rfl | rfl
            · dsimp only [pin5, pin]
              rw [Function.update_of_ne (hne 0 4 (by decide)),
                Function.update_of_ne (hne 0 3 (by decide)),
                Function.update_of_ne (hne 0 2 (by decide)),
                Function.update_of_ne (hne 0 1 (by decide)), Function.update_self]
            · dsimp only [pin5, pin]
              rw [Function.update_of_ne (hne 1 4 (by decide)),
                Function.update_of_ne (hne 1 3 (by decide)),
                Function.update_of_ne (hne 1 2 (by decide)), Function.update_self]
            · dsimp only [pin5, pin]
              rw [Function.update_of_ne (hne 2 4 (by decide)),
                Function.update_of_ne (hne 2 3 (by decide)), Function.update_self]
            · dsimp only [pin5, pin]
              rw [Function.update_of_ne (hne 3 4 (by decide)), Function.update_self]
            · dsimp only [pin5, pin]
              rw [Function.update_self]
          rw [hpin_at j] at hh
          cases hb : b j <;> cases hw : w (cycN j)
          · rfl
          · exfalso; rw [hb, hw] at hh; simp only [prob, Bool.false_eq_true, ↓reduceIte,
              Set.Icc.coe_zero, lt_self_iff_false] at hh
          · exfalso; rw [hb, hw] at hh; simp only [prob, Bool.false_eq_true, ↓reduceIte,
              Set.Icc.coe_one, sub_self, lt_self_iff_false] at hh
          · rfl
        have hpw : patch5 (out5 b) w = w := by
          funext d
          have hne (u v : Fin 5) (huv : u ≠ v) : cEdge5 u ≠ cEdge5 v := fun h => huv (cEdge5_inj h)
          by_cases h0 : d = cycN 0
          · subst d; dsimp only [patch5, out5]
            rw [if_pos rfl, if_pos rfl, hwb 0]
          by_cases h1 : d = cycN 1
          · subst d; dsimp only [patch5, out5]
            rw [if_neg h0, if_pos rfl, if_neg (hne 1 0 (by decide)), if_pos rfl, hwb 1]
          by_cases h2 : d = cycN 2
          · subst d; dsimp only [patch5, out5]
            rw [if_neg h0, if_neg h1, if_pos rfl,
              if_neg (hne 2 0 (by decide)), if_neg (hne 2 1 (by decide)), if_pos rfl, hwb 2]
          by_cases h3 : d = cycN 3
          · subst d; dsimp only [patch5, out5]
            rw [if_neg h0, if_neg h1, if_neg h2, if_pos rfl,
              if_neg (hne 3 0 (by decide)), if_neg (hne 3 1 (by decide)),
              if_neg (hne 3 2 (by decide)), if_pos rfl, hwb 3]
          by_cases h4 : d = cycN 4
          · subst d; dsimp only [patch5, out5]
            rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos rfl,
              if_neg (hne 4 0 (by decide)), if_neg (hne 4 1 (by decide)),
              if_neg (hne 4 2 (by decide)), if_neg (hne 4 3 (by decide)), if_pos rfl, hwb 4]
          dsimp only [patch5]
          rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
        congr 1; dsimp only; rw [hpw, unanimous, hSeq, Finset.prod_image (fun i _ j _ h => he_inj h)]
      rw [h1]
      have hign_c (j : Fin 5) (q : Die n → I) (s : Bool) :
          avg (pin q (cycN j) s) (fun w => ∏ i : Fin 5, face bl (t (e i) (fun x => patch5 (out5 b) w x.val))) =
          avg q (fun w => ∏ i : Fin 5, face bl (t (e i) (fun x => patch5 (out5 b) w x.val))) := by
        apply pin_ign; intro x y hxy
        apply Finset.prod_congr rfl; intro i _
        congr 1; congr 1; funext x'
        dsimp only [patch5]
        by_cases h0 : x'.val = cycN 0; · simp [h0]
        by_cases h1 : x'.val = cycN 1; · simp [h1]
        by_cases h2 : x'.val = cycN 2; · simp [h2]
        by_cases h3 : x'.val = cycN 3; · simp [h3]
        by_cases h4 : x'.val = cycN 4; · simp [h4]
        simp [h0, h1, h2, h3, h4, hxy x'.val (by fin_cases j <;> assumption)]
      dsimp only [pin5]
      rw [hign_c 4, hign_c 3, hign_c 2, hign_c 1, hign_c 0]
    have hsplit_sum (q : Die n → I) (d : Die n) (f : Outcome n → ℝ) :
        avg q f = ∑ b : Bool, prob (q d) b * avg (pin q d b) f := by
      rw [avg_split q d f, Fintype.sum_bool, prob, prob]
      simp only [Bool.false_eq_true, ↓reduceIte]; ring
    have hlhs : col p t S bl =
        ∑ b : Fin 5 → Bool, (∏ i : Fin 5, prob (p (cycN i)) (b i)) *
          ∏ i : Fin 5, face bl (⟨F i (out5 b), hF_valid.bound i (out5 b)⟩ : I) := by
      have hval_eval (b : Fin 5 → Bool) :
          avg (pin5 b) (unanimous t S bl) =
          ∏ i : Fin 5, face bl (⟨F i (out5 b), hF_valid.bound i (out5 b)⟩ : I) := by
        rw [hval_b, patch5_indep]
        exact Finset.prod_congr rfl fun i _ => hface_avg i _
      have hstep (q : Die n → I) (d : Die n) (f : Outcome n → ℝ) := hsplit_sum q d f
      have hq4 (b0 b1 b2 b3 : Bool) :
          avg (pin (pin (pin (pin p (cycN 0) b0) (cycN 1) b1) (cycN 2) b2) (cycN 3) b3) (unanimous t S bl) =
          ∑ b4 : Bool, prob (p (cycN 4)) b4 *
            ∏ i : Fin 5, face bl (⟨F i (out5 ![b0, b1, b2, b3, b4]), hF_valid.bound i _⟩ : I) := by
        rw [hstep _ (cycN 4)]
        apply Finset.sum_congr rfl; intro b4 _
        have hupd : pin (pin (pin (pin p (cycN 0) b0) (cycN 1) b1) (cycN 2) b2) (cycN 3) b3 (cycN 4) =
            p (cycN 4) := by
          simp [pin, cycN_inj.eq_iff]
        rw [hupd]
        congr 1
        exact hval_eval ![b0, b1, b2, b3, b4]
      have hq3 (b0 b1 b2 : Bool) :
          avg (pin (pin (pin p (cycN 0) b0) (cycN 1) b1) (cycN 2) b2) (unanimous t S bl) =
          ∑ b3 : Bool, ∑ b4 : Bool, prob (p (cycN 3)) b3 * prob (p (cycN 4)) b4 *
            ∏ i : Fin 5, face bl (⟨F i (out5 ![b0, b1, b2, b3, b4]), hF_valid.bound i _⟩ : I) := by
        rw [hstep _ (cycN 3)]
        apply Finset.sum_congr rfl; intro b3 _
        have hupd : pin (pin (pin p (cycN 0) b0) (cycN 1) b1) (cycN 2) b2 (cycN 3) = p (cycN 3) := by
          simp [pin, cycN_inj.eq_iff]
        rw [hupd, hq4, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b4 _; ring
      have hq2 (b0 b1 : Bool) :
          avg (pin (pin p (cycN 0) b0) (cycN 1) b1) (unanimous t S bl) =
          ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool,
            prob (p (cycN 2)) b2 * prob (p (cycN 3)) b3 * prob (p (cycN 4)) b4 *
            ∏ i : Fin 5, face bl (⟨F i (out5 ![b0, b1, b2, b3, b4]), hF_valid.bound i _⟩ : I) := by
        rw [hstep _ (cycN 2)]
        apply Finset.sum_congr rfl; intro b2 _
        have hupd : pin (pin p (cycN 0) b0) (cycN 1) b1 (cycN 2) = p (cycN 2) := by
          simp [pin, cycN_inj.eq_iff]
        rw [hupd, hq3, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b3 _; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b4 _; ring
      have hq1 (b0 : Bool) :
          avg (pin p (cycN 0) b0) (unanimous t S bl) =
          ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool,
            prob (p (cycN 1)) b1 * prob (p (cycN 2)) b2 * prob (p (cycN 3)) b3 * prob (p (cycN 4)) b4 *
            ∏ i : Fin 5, face bl (⟨F i (out5 ![b0, b1, b2, b3, b4]), hF_valid.bound i _⟩ : I) := by
        rw [hstep _ (cycN 1)]
        apply Finset.sum_congr rfl; intro b1 _
        have hupd : pin p (cycN 0) b0 (cycN 1) = p (cycN 1) := by
          simp [pin, cycN_inj.eq_iff]
        rw [hupd, hq2, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b2 _; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b3 _; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b4 _; ring
      unfold col
      rw [hstep p (cycN 0), sum_bool5]
      apply Finset.sum_congr rfl; intro b0 _
      rw [hq1, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b1 _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b2 _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b3 _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b4 _
      rw [Fin.prod_univ_five, Fin.prod_univ_five]
      have hv0 : (![b0, b1, b2, b3, b4] : Fin 5 → Bool) 0 = b0 := rfl
      have hv1 : (![b0, b1, b2, b3, b4] : Fin 5 → Bool) 1 = b1 := rfl
      have hv2 : (![b0, b1, b2, b3, b4] : Fin 5 → Bool) 2 = b2 := rfl
      have hv3 : (![b0, b1, b2, b3, b4] : Fin 5 → Bool) 3 = b3 := rfl
      have hv4 : (![b0, b1, b2, b3, b4] : Fin 5 → Bool) 4 = b4 := rfl
      rw [hv0, hv1, hv2, hv3, hv4]
      ring
    have hrhs : avg p5 (fun z => ∏ i : Fin 5, face bl (⟨F i z, hF_valid.bound i z⟩ : I)) =
        ∑ b : Fin 5 → Bool, (∏ i : Fin 5, prob (p (cycN i)) (b i)) *
          ∏ i : Fin 5, face bl (⟨F i (out5 b), hF_valid.bound i (out5 b)⟩ : I) := by
      unfold avg
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun z : Outcome 5 => fun i => z (cEdge5 i))
        (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro b _
      have heq_f : ∀ z ∈ Finset.univ.filter (fun z : Outcome 5 => (fun i => z (cEdge5 i)) = b),
          mass p5 z * (∏ i : Fin 5, face bl (⟨F i z, hF_valid.bound i z⟩ : I)) =
          mass p5 z * (∏ i : Fin 5, face bl (⟨F i (out5 b), hF_valid.bound i (out5 b)⟩ : I)) := by
        intro z hz
        congr 1; apply Finset.prod_congr rfl; intro i _
        have hF_eq : F i z = F i (out5 b) := hF_on i z (out5 b) fun d hd => by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
          have hcb := congrFun (Finset.mem_filter.mp hz).2 j
          have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by fin_cases j <;> simp
          rcases hj with rfl | rfl | rfl | rfl | rfl <;>
            simp [out5, cEdge5_inj.eq_iff] <;> exact hcb
        have hsub : (⟨F i z, hF_valid.bound i z⟩ : I) = ⟨F i (out5 b), hF_valid.bound i (out5 b)⟩ :=
          Subtype.ext hF_eq
        rw [hsub]
      rw [Finset.sum_congr rfl heq_f, ← Finset.sum_mul]
      congr 1
      have hsum_mass : ∑ z ∈ Finset.univ.filter (fun z : Outcome 5 => (fun i => z (cEdge5 i)) = b), mass p5 z =
          ∏ i : Fin 5, prob (p (cycN i)) (b i) := by
        have hpart : ∀ z : Outcome 5, mass p5 z =
            (∏ d ∈ c5Edges, prob (p5 d) (z d)) * (∏ d ∈ Finset.univ \ c5Edges, prob (p5 d) (z d)) := fun z => by
          rw [mass_at, mul_comm, Finset.prod_sdiff (Finset.subset_univ c5Edges)]
        simp_rw [hpart]
        have hconst : ∀ z ∈ Finset.univ.filter (fun z : Outcome 5 => (fun i => z (cEdge5 i)) = b),
            (∏ d ∈ c5Edges, prob (p5 d) (z d)) = ∏ i : Fin 5, prob (p (cycN i)) (b i) := by
          intro z hz
          rw [c5Edges, Finset.prod_image (fun i _ j _ h => cEdge5_inj h)]
          apply Finset.prod_congr rfl; intro i _
          have hcb := congrFun (Finset.mem_filter.mp hz).2 i
          rw [hcb]
        rw [Finset.sum_congr rfl fun z hz => by rw [hconst z hz], ← Finset.mul_sum]
        have hrest_one : ∑ z ∈ Finset.univ.filter (fun z : Outcome 5 => (fun i => z (cEdge5 i)) = b),
            ∏ d ∈ Finset.univ \ c5Edges, prob (p5 d) (z d) = 1 := by
          let R := Finset.univ \ c5Edges
          let eR : (R → Bool) ≃ {z : Outcome 5 // (fun i => z (cEdge5 i)) = b} :=
            { toFun := fun r => ⟨fun d => if h : d ∈ R then r ⟨d, h⟩
                else if d = cEdge5 0 then b 0 else if d = cEdge5 1 then b 1
                else if d = cEdge5 2 then b 2 else if d = cEdge5 3 then b 3 else b 4,
                funext fun i => by
                  have hnot : cEdge5 i ∉ R := fun h =>
                    (Finset.mem_sdiff.mp h).2 (by rw [c5Edges]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
                  dsimp only
                  rw [dif_neg hnot]
                  fin_cases i <;> simp [cEdge5_inj.eq_iff]⟩
              invFun := fun z r => z.1 r.1
              left_inv := fun r => funext fun ⟨d, hd⟩ => by simp [hd]
              right_inv := fun ⟨z, hz⟩ => Subtype.ext <| funext fun d => by
                by_cases hd : d ∈ R
                · simp [hd]
                · have hmem : d ∈ c5Edges := by
                    by_contra hnot; exact hd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ d, hnot⟩)
                  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem
                  have hcb := congrFun hz j
                  dsimp only
                  rw [dif_neg hd]
                  fin_cases j <;> simp [cEdge5_inj.eq_iff] <;> exact hcb.symm }
          have hsum_sub : ∑ z ∈ Finset.univ.filter (fun z : Outcome 5 => (fun i => z (cEdge5 i)) = b),
              ∏ d ∈ R, prob (p5 d) (z d) =
              ∑ z : {z : Outcome 5 // (fun i => z (cEdge5 i)) = b}, ∏ d ∈ R, prob (p5 d) (z.1 d) :=
            Finset.sum_subtype _ (fun z => by simp [Finset.mem_filter]) _
          rw [hsum_sub, ← Equiv.sum_comp eR]
          have heq_r (r : R → Bool) : (∏ d ∈ R, prob (p5 d) ((eR r).1 d)) = ∏ d : R, prob (p5 d.1) (r d) := by
            rw [← Finset.prod_coe_sort R]
            apply Finset.prod_congr rfl; intro ⟨d, hd⟩ _; simp [eR, hd]
          simp_rw [heq_r]
          rw [← Fintype.prod_sum]
          apply Finset.prod_eq_one; intro d _; simp [Fintype.sum_bool, prob]
        rw [hrest_one, mul_one]
      exact hsum_mass
    rw [hlhs, hrhs]
  have hH_le : col p t S true ≤ headPoly q5 t5 := by
    rw [hcol_eq true]
    exact hH5
  have hT_le : col p t S false ≤ tailPoly q5 t5 := by
    rw [hcol_eq false]
    have hl : avg p5 (fun z => ∏ i : Fin 5, face false (⟨F i z, hF_valid.bound i z⟩ : I)) =
        BinaryReduction.Rigidity.allProb p5 (fun i z => 1 - F i z) := by
      simp [avg, BinaryReduction.Rigidity.allProb, face]
    rw [hl]; exact hT5
  have hmul := mul_le_mul hH_le hT_le (col_nn _ _ _ _) ((col_nn _ _ _ _).trans hH_le)
  exact hmul.trans (c5_bin_mul_le q5 t5 ht5 hq5_live)

/-! ## 4. Main consequences for all odd n ≥ 5 and for 7 players -/

/-- Strengthened explicit rational lower bound `(2197/8000) * 2^(-m) ∈ groupPairsValues m`. -/
theorem sharp_const_mem (m : ℕ) :
    (2197 / 8000 : ℝ) * (1 / 2 : ℝ) ^ m ∈ groupPairsValues m := by
  refine ⟨7 / 20, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  norm_num

/-- Every `C_5` subset with `k` detached pairs (for any odd `n = 5 + 2k ≥ 5`) scores strictly below
`max groupPairsValues ((n - 3) / 2)`. -/
theorem c5_floorPay_lt {n k : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (hS : S.card = 5) (hc5 : IsC5 p S) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    floorPay p t S k a < w := by
  have hlow : (2197 / 8000 : ℝ) * (1 / 2 : ℝ) ^ ((n - 3) / 2) ≤ w :=
    hw.2 (sharp_const_mem ((n - 3) / 2))
  have hm : (n - 3) / 2 = k + 1 := by omega
  have ha1 : (a : ℝ) * (1 - (a : ℝ)) ≤ 1 / 4 := by linarith only [sq_nonneg (2 * (a : ℝ) - 1)]
  have hak : (a : ℝ) ^ k * (1 - (a : ℝ)) ^ k ≤ (1 / 4 : ℝ) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg a.property.1 (sub_nonneg.mpr a.property.2)) ha1 k
  have hf0 : 0 ≤ floorPay p t S k a :=
    le_min (mul_nonneg (pow_nonneg a.property.1 k) (col_nn _ _ _ _))
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr a.property.2) k) (col_nn _ _ _ _))
  have hsq : (floorPay p t S k a) ^ 2 ≤ (17 / 1000 : ℝ) * (1 / 4 : ℝ) ^ k := by
    have h1 := min_le_left ((a : ℝ) ^ k * col p t S true) ((1 - (a : ℝ)) ^ k * col p t S false)
    have h2 := min_le_right ((a : ℝ) ^ k * col p t S true) ((1 - (a : ℝ)) ^ k * col p t S false)
    calc
      (floorPay p t S k a) ^ 2 = floorPay p t S k a * floorPay p t S k a := sq _
      _ ≤ ((a : ℝ) ^ k * col p t S true) * ((1 - (a : ℝ)) ^ k * col p t S false) :=
          mul_le_mul h1 h2 hf0 (mul_nonneg (pow_nonneg a.property.1 k) (col_nn _ _ _ _))
      _ = (col p t S true * col p t S false) * ((a : ℝ) ^ k * (1 - (a : ℝ)) ^ k) := by ring
      _ ≤ (17 / 1000 : ℝ) * (1 / 4 : ℝ) ^ k :=
          mul_le_mul (c5_col_mul_le p t hc5) hak
            (mul_nonneg (pow_nonneg a.property.1 k) (pow_nonneg (sub_nonneg.mpr a.property.2) k))
            (by norm_num)
  have hlt_sq : (floorPay p t S k a) ^ 2 < ((2197 / 8000 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) ^ 2 := by
    have hrhs : ((2197 / 8000 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) ^ 2 =
        ((2197 / 8000 : ℝ) ^ 2 / 4) * (1 / 4 : ℝ) ^ k := by
      rw [mul_pow, ← pow_mul, show (k + 1) * 2 = 2 * k + 2 by omega, pow_add, pow_mul]
      norm_num; ring
    rw [hrhs]
    have hnum : (17 / 1000 : ℝ) < (2197 / 8000 : ℝ) ^ 2 / 4 := by norm_num
    have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
    linarith only [hsq, mul_lt_mul_of_pos_right hnum hpos]
  have hlt : floorPay p t S k a < (2197 / 8000 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by
    by_contra! hge
    have h0 : 0 ≤ (2197 / 8000 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by positivity
    linarith only [hlt_sq, pow_le_pow_left₀ h0 hge 2]
  exact hlt.trans_le (hm ▸ hlow)

/-- Sharpened 5-player witness structure for ALL odd `n ≥ 5` (tightening `H1` of R3):
Hall-free, minimum live degree ≥ 2, and at least 6 live internal edges! -/
theorem five_liveIn_ge_six {n k : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (hS : S.card = 5) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w)
    (hgt : w < floorPay p t S k a) :
    HallFree p S ∧ (∀ i ∈ S, 2 ≤ (adjSet p S i).card) ∧ 6 ≤ (liveIn p S).card := by
  obtain ⟨hh, hdeg, h5⟩ := five_min_deg_ge_two ho hn p t hs hS a hw hgt
  refine ⟨hh, hdeg, ?_⟩
  by_contra! hlt
  have hc5 := five_eq_five_is_c5 p hS hdeg (by omega)
  exact (c5_floorPay_lt ho hn p t hs hS hc5 a hw).not_gt hgt


end
end CycleFive

open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel CycleFive

private def NoPairPeel {n : ℕ} (p : Die n → I) (t : Table n) (S : Finset (Fin n)) : Prop :=
  ∀ (i j : Fin n) (A : Finset (Fin n)), i ≠ j → i ∉ A → j ∉ A →
    S = insert i (insert j A) →
    ¬ ∃ a : I, ∀ b : Bool, col p t (insert i (insert j A)) b ≤ prob a b * col p t A b

def H1 : Prop :=
  ∀ (n : ℕ), Odd n → 5 ≤ n →
  ∀ (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (r : I) (k : ℕ),
    Admissible t → n = S.card + 2 * k → S.card = 5 →
    HallFree p S → (∀ i ∈ S, 2 ≤ (adjSet p S i).card) → (liveIn p S).card = 6 →
    ∀ c, IsGreatest (groupPairsValues ((n - 3) / 2)) c →
      min ((r : ℝ) ^ k * col p t S true) ((1 - (r : ℝ)) ^ k * col p t S false) ≤ c

def H2 : Prop :=
  ∀ (n : ℕ), Odd n → 5 ≤ n →
  ∀ (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (r : I) (k : ℕ),
    Admissible t → n = S.card + 2 * k → S.card = 5 →
    HallFree p S → (∀ i ∈ S, 2 ≤ (adjSet p S i).card) → (liveIn p S).card = 7 →
    ∀ c, IsGreatest (groupPairsValues ((n - 3) / 2)) c →
      min ((r : ℝ) ^ k * col p t S true) ((1 - (r : ℝ)) ^ k * col p t S false) ≤ c

def H3 : Prop :=
  ∀ (n : ℕ), Odd n → 5 ≤ n →
  ∀ (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (r : I) (k : ℕ),
    Admissible t → n = S.card + 2 * k → S.card = 5 → NoPairPeel p t S →
    HallFree p S → (∀ i ∈ S, 2 ≤ (adjSet p S i).card) → 8 ≤ (liveIn p S).card →
    ∀ c, IsGreatest (groupPairsValues ((n - 3) / 2)) c →
      min ((r : ℝ) ^ k * col p t S true) ((1 - (r : ℝ)) ^ k * col p t S false) ≤ c

theorem main : H1 → H2 → H3 → OMA.R_matching_pennies_pairwise_shared_dice_R3.H1 := by
  intro h1 h2 h3 n ho hn p t S r k ht hcard hS5 hterm c hc
  by_contra! hgt
  have hfp : c < floorPay p t S k r := hgt
  have hge5 : 5 ≤ S.card := witness_card_ge_five ho hn p t hcard r hc hfp
  have hSeq5 : S.card = 5 := le_antisymm hS5 hge5
  obtain ⟨hhall, hdeg2, hge6⟩ := five_liveIn_ge_six ho hn p t hcard hSeq5 r hc hfp
  have hnp : NoPairPeel p t S := by
    intro i j A hij hi hj hSA hp
    exact hterm i j A hij hi hj hSA ((passes_iff p t hij hi hj).mpr hp)
  rcases (by omega : (liveIn p S).card = 6 ∨ (liveIn p S).card = 7 ∨ 8 ≤ (liveIn p S).card) with h6 | h7 | h8
  · exact (not_lt.mpr (h1 n ho hn p t S r k ht hcard hSeq5 hhall hdeg2 h6 c hc)) hgt
  · exact (not_lt.mpr (h2 n ho hn p t S r k ht hcard hSeq5 hhall hdeg2 h7 c hc)) hgt
  · exact (not_lt.mpr (h3 n ho hn p t S r k ht hcard hSeq5 hnp hhall hdeg2 h8 c hc)) hgt

end OMA.R_matching_pennies_pairwise_shared_dice_R3_H1_R1
