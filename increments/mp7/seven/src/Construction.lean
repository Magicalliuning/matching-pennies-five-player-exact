import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Matching pennies with pairwise shared dice: the value for an odd number of players

Source: https://arxiv.org/abs/2601.18303 (Brice, Henzinger, Thejaswini, Dicey Games, v2:
the game of Section 6 and the odd case of Conjecture 32), in the refined form asked on the
problem page https://lefttosolve.com/p/matching-pennies-pairwise-shared-dice

Let `n ≥ 2`. For each pair `{i, j} ⊆ {1, …, n}` let `u_ij` be an independent uniform random
variable on `[0, 1]` (a die), seen only by players `i` and `j`. Player `i` chooses a measurable
function `f_i : [0, 1]^(n-1) → [0, 1]` of the `n - 1` dice they see, and says Heads with
probability `f_i`, otherwise Tails (given the dice, the players randomise independently). The
Devil, who knows the functions but not the dice, names Heads or Tails, and the team wins if all
`n` players say what the Devil named. The value of the game is
`v_n = sup over f_1, …, f_n of min (E ∏_{i=1}^n f_i, E ∏_{i=1}^n (1 - f_i))`.
With `m = (n - 3) / 2`, is it true that
`v_n = max over a, p ∈ [0, 1] of min ((1 - a)^3 p^m, (3a^2 - 2a^3) (1 - p)^m)`
for every odd `n ≥ 5`?

The right-hand side is attained by one group of three players and `m` pairs: each player of the
group says Tails if at least one of the two dice shared inside the group is below `a`, and each
pair uses its common die to say Heads together with probability `p`; all other dice are ignored.
The paper solves `n = 3` (Theorem 6: value `β = 3α^2 - 2α^3 ≈ 0.2781`, where `α` is the root of
`X^3 - 3X + 1` in `[0, 1]`) and conjectures `v_n = 2^(-(n-3)/2) β` for odd `n` (Conjecture 32,
the case `a = α`, `p = 1/2` of the construction). For `n = 5` the construction does better:
`a = 44/125`, `p = 555632/1087073` give `295285625712/2123189453125 ≈ 0.1390764`, more than
`β/2 ≈ 0.13903`. The question asks whether the construction is optimal for every odd `n ≥ 5`.

Conventions:
- A yes/no question: `main` states the affirmative, as asked.
- Players are `Fin n` (numbered `0, …, n-1` instead of `1, …, n`). The dice are indexed by the
  unordered pairs of distinct players, `Die n = {s : Finset (Fin n) // s.card = 2}`. Player `i`
  sees exactly the `n - 1` dice `SeenDie n i = {d : Die n // i ∈ d.1}`: a roll
  `u : Die n → unitInterval` shows player `i` its restriction `fun d => u d.1`, so the die of
  `{i, j}` is seen by `i` and `j` only.
- `[0, 1]` is Mathlib's `unitInterval`, whose `volume` is Lebesgue measure on `[0, 1]`, a
  probability measure. The dice are independent: their joint law `diceLaw n` is
  `Measure.pi fun _ => volume`.
- A strategy of player `i` is `f i : (SeenDie n i → unitInterval) → unitInterval`, measurable for
  the product (Borel) σ-algebra: `f i r` is the probability that `i` says Heads when its dice
  show `r`. This follows the problem page, which lets players also randomise privately; the
  paper's Definition 3 uses deterministic strategies, the special case of `{0, 1}`-valued `f i`.
- Given the dice, the players randomise independently, so the probabilities that all say Heads,
  or all say Tails, are `E ∏ f_i` and `E ∏ (1 - f_i)` (`probAllHeads`, `probAllTails`: integrals
  of bounded measurable functions against `diceLaw n`). The Devil names the less likely of the
  two, so a profile is worth their minimum.
- `value n` is `v_n`: the `sSup` of these minima over all measurable profiles. The set is
  nonempty (constant strategies) and bounded above by `1`, so this is a genuine supremum.
- The maximum over `a, p ∈ [0, 1]` (a continuous function on a compact set, so attained) is
  stated with `IsGreatest`: `v_n` is one of the values `groupPairsValues m` and none exceeds it.
- `m = (n - 3) / 2` is natural-number division, exact for odd `n ≥ 5` (`m ≥ 1`); `p ^ m` and the
  other powers are natural-number powers of reals.

Not stated here: the even case of Conjecture 32 (`v_n = 2^(-n/2)` for even `n`), and `n = 3`,
which the paper settles.

Credit: @cenyejinxi
-/

namespace OMA.S_matching_pennies_pairwise_shared_dice

open MeasureTheory

/-- The dice: one for each unordered pair `{i, j}` of distinct players `i j : Fin n`. -/
abbrev Die (n : ℕ) : Type := {s : Finset (Fin n) // s.card = 2}

/-- The dice seen by player `i`: those of the pairs containing `i` (there are `n - 1`). -/
abbrev SeenDie (n : ℕ) (i : Fin n) : Type := {d : Die n // i ∈ d.1}

/-- The joint law of the dice: independent, each uniform on `[0, 1]`. -/
noncomputable def diceLaw (n : ℕ) : Measure (Die n → unitInterval) :=
  Measure.pi fun _ => volume

/-- A strategy profile: player `i` says Heads with probability `f i r` when the dice it sees
show `r`, and Tails otherwise. -/
abbrev Profile (n : ℕ) : Type := (i : Fin n) → (SeenDie n i → unitInterval) → unitInterval

/-- The probability that every player says Heads: `E ∏ i, f_i`. -/
noncomputable def probAllHeads {n : ℕ} (f : Profile n) : ℝ :=
  ∫ u, ∏ i, ((f i fun d => u d.1 : unitInterval) : ℝ) ∂diceLaw n

/-- The probability that every player says Tails: `E ∏ i, (1 - f_i)`. -/
noncomputable def probAllTails {n : ℕ} (f : Profile n) : ℝ :=
  ∫ u, ∏ i, (1 - ((f i fun d => u d.1 : unitInterval) : ℝ)) ∂diceLaw n

/-- The value `v_n` of the game: the supremum, over all profiles of measurable strategies, of the
winning probability `min (E ∏ f_i) (E ∏ (1 - f_i))` against a Devil who knows the profile. -/
noncomputable def value (n : ℕ) : ℝ :=
  sSup {w | ∃ f : Profile n, (∀ i, Measurable (f i)) ∧ w = min (probAllHeads f) (probAllTails f)}

/-- The values `min ((1 - a)^3 p^m, (3a^2 - 2a^3) (1 - p)^m)` for `a, p ∈ [0, 1]`: the winning
probabilities of one group of three and `m` pairs. -/
def groupPairsValues (m : ℕ) : Set ℝ :=
  {w | ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ p ∈ Set.Icc (0 : ℝ) 1,
    w = min ((1 - a) ^ 3 * p ^ m) ((3 * a ^ 2 - 2 * a ^ 3) * (1 - p) ^ m)}


/-! ## The scalar optimum of the proposed construction -/

noncomputable def pairBias (r : ℝ) : ℝ := 2 * r^2 / (1+r)
noncomputable def headScore (m : ℕ) (x p : ℝ) : ℝ := x^3 * p^m
noncomputable def tailScore (m : ℕ) (x p : ℝ) : ℝ :=
  (1-x)^2 * (1+2*x) * (1-p)^m

lemma bias_range {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    pairBias r ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨h0,h1⟩ := hr
  unfold pairBias
  refine ⟨by positivity, (div_lt_one (by positivity : 0 < 1 + r)).2 ?_⟩
  nlinarith [mul_pos (sub_pos.mpr h1) (show 0 < 1+2*r by positivity)]

theorem balanced_root (m : ℕ) (hm : 0 < m) :
    ∃ r ∈ Set.Ioo (0:ℝ) 1,
      headScore m r (pairBias r) = tailScore m r (pairBias r) := by
  let f : ℝ → ℝ := fun x => headScore m x (pairBias x) - tailScore m x (pairBias x)
  have hc : ContinuousOn f (Set.Icc (0:ℝ) 1) := by
    have hq : ContinuousOn pairBias (Set.Icc (0:ℝ) 1) := by
      unfold pairBias
      refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
      intro x hx
      have hx0 := hx.1
      positivity
    unfold f headScore tailScore
    fun_prop
  have hz : f 0 = -1 := by norm_num [f, headScore, tailScore, pairBias, zero_pow hm.ne']
  have ho : f 1 = 1 := by norm_num [f, headScore, tailScore, pairBias, zero_pow hm.ne']
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hc
    (show (0:ℝ) ∈ Set.Icc (f 0) (f 1) by rw [hz, ho]; constructor <;> norm_num)
  refine ⟨r, ⟨hr.1.lt_of_ne ?_, hr.2.lt_of_ne ?_⟩, sub_eq_zero.mp he⟩
  · rintro rfl
    linarith
  · rintro rfl
    linarith

private lemma log_step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ (x-y)/y := by
  rw [← Real.log_div hx.ne' hy.ne', sub_div, div_self hy.ne']
  exact Real.log_le_sub_one_of_pos (by positivity)

lemma balanced_dominates {m : ℕ} (hm : 0 < m)
    {r q : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) (hq : q = pairBias r)
    (hb : headScore m r q = tailScore m r q)
    {x p : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    min (headScore m x p) (tailScore m x p) ≤ headScore m r q := by
  have hqr : q ∈ Set.Ioo (0:ℝ) 1 := hq.symm ▸ bias_range hr
  obtain ⟨hr0,hr1⟩ := hr
  obtain ⟨hq0,hq1⟩ := hqr
  have hr' : 0 < 1-r := sub_pos.mpr hr1
  have hq' : 0 < 1-q := sub_pos.mpr hq1
  have hv : 0 < headScore m r q := by unfold headScore; positivity
  by_contra! h
  obtain ⟨hh,ht⟩ := lt_min_iff.mp h
  rw [hb] at ht
  have hv' := hv
  rw [hb] at hv'
  obtain ⟨hx0,hx1⟩ := hx
  obtain ⟨hp0,hp1⟩ := hp
  have hxpos : 0 < x := hx0.lt_of_ne (by
    rintro rfl
    norm_num [headScore] at hh
    exact (not_lt_of_ge hv.le) hh)
  have hppos : 0 < p := hp0.lt_of_ne (by
    rintro rfl
    simp [headScore, zero_pow hm.ne'] at hh
    exact (not_lt_of_ge hv.le) hh)
  have hx' : 0 < 1-x := sub_pos.mpr (hx1.lt_of_ne (by
    rintro rfl
    simp [tailScore] at ht
    exact (not_lt_of_ge hv'.le) ht))
  have hp' : 0 < 1-p := sub_pos.mpr (hp1.lt_of_ne (by
    rintro rfl
    simp [tailScore, zero_pow hm.ne'] at ht
    exact (not_lt_of_ge hv'.le) ht))
  have hha : 0 < 3*((x-r)/r) + m*((p-q)/q) := by
    have hlog := Real.log_lt_log hv hh
    unfold headScore at hlog
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)] at hlog
    simp only [Real.log_pow] at hlog
    push_cast at hlog
    linarith only [hlog, log_step hxpos hr0,
      mul_le_mul_of_nonneg_left (log_step hppos hq0) (Nat.cast_nonneg (α := ℝ) m)]
  have hta : 0 < 2*((r-x)/(1-r)) + (2*(x-r))/(1+2*r) + m*((q-p)/(1-q)) := by
    have hlog := Real.log_lt_log hv' ht
    unfold tailScore at hlog
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)] at hlog
    simp only [Real.log_pow] at hlog
    push_cast at hlog
    have hxstep := log_step hx' hr'
    have hxstep' := log_step (show 0 < 1 + 2*x by positivity)
      (show 0 < 1 + 2*r by positivity)
    have hpstep := log_step hp' hq'
    rw [show 1-x-(1-r) = r-x by ring] at hxstep
    rw [show 1+2*x-(1+2*r)=2*(x-r) by ring] at hxstep'
    rw [show 1-p-(1-q)=q-p by ring] at hpstep
    linarith only [hlog, hxstep, hxstep',
      mul_le_mul_of_nonneg_left hpstep (Nat.cast_nonneg (α := ℝ) m)]
  have z : q * (3*((x-r)/r) + m*((p-q)/q)) +
      (1-q) * (2*((r-x)/(1-r)) + (2*(x-r))/(1+2*r) + m*((q-p)/(1-q))) = 0 := by
    rw [mul_add q, mul_left_comm q (m:ℝ), mul_div_cancel₀ _ hq0.ne',
        mul_add (1-q), mul_left_comm (1-q) (m:ℝ), mul_div_cancel₀ _ hq'.ne']
    rw [hq]
    unfold pairBias
    field_simp
    ring
  exact (ne_of_gt (add_pos (mul_pos hq0 hha) (mul_pos hq' hta))) z

theorem benchmark_max (m : ℕ) (hm : 0 < m) :
    ∃ r ∈ Set.Ioo (0:ℝ) 1,
      headScore m r (pairBias r) = tailScore m r (pairBias r) ∧
      IsGreatest (groupPairsValues m) (headScore m r (pairBias r)) := by
  obtain ⟨r,hr,hb⟩ := balanced_root m hm
  refine ⟨r,hr,hb,?_,?_⟩
  · refine ⟨1-r,⟨sub_nonneg.mpr hr.2.le,sub_le_self _ hr.1.le⟩,
      pairBias r,Set.Ioo_subset_Icc_self (bias_range hr),?_⟩
    rw [show 1-(1-r) = r by ring, show 3*(1-r)^2-2*(1-r)^3 = (1-r)^2*(1+2*r) by ring]
    change headScore m r (pairBias r) =
      min (headScore m r (pairBias r)) (tailScore m r (pairBias r))
    rw [hb, min_self]
  · rintro _ ⟨a,ha,p,hp,rfl⟩
    have h := balanced_dominates hm hr rfl hb
      (x := 1-a) ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩ hp
    unfold headScore tailScore at h
    rw [show (1-(1-a))^2*(1+2*(1-a))=3*a^2-2*a^3 by ring] at h
    exact h


/-! ## The triangle and the disjoint pairs as actual dice in the statement -/

variable {n m : ℕ}

/-- Three distinct dice, disjoint from the pair dice. The condition on vertices
lets each of the three exceptional players see at least two triangle dice. -/
structure Blocks (n m : ℕ) where
  A : Die n
  B : Die n
  C : Die n
  P : Finset (Die n)
  hAB : A ≠ B
  hAC : A ≠ C
  hBC : B ≠ C
  hA : A ∉ P
  hB : B ∉ P
  hC : C ∉ P
  hcard : P.card = m
  cover : ∀ i : Fin n, (∃ d ∈ P, i ∈ d.val) ∨
    (i ∈ A.val ∧ i ∈ B.val) ∨ (i ∈ B.val ∧ i ∈ C.val) ∨ (i ∈ A.val ∧ i ∈ C.val)

abbrev Player (m : ℕ) := Fin 3 ⊕ (Fin m × Bool)

private def link (e : Player m ≃ Fin n) (x y : Player m) (h : x ≠ y) : Die n :=
  ⟨{e x, e y}, Finset.card_pair (e.injective.ne h)⟩

private lemma mem_link (e : Player m ≃ Fin n) (z x y : Player m) (h : x ≠ y) :
    e z ∈ (link e x y h).val ↔ z = x ∨ z = y := by
  simp [link]

theorem blocks_exist (hn : n = 3 + 2*m) : Nonempty (Blocks n m) := by
  let e : Player m ≃ Fin n := Fintype.equivFinOfCardEq (by
    simp [Player, hn, Nat.mul_comm])
  let u : Player m := Sum.inl 0
  let v : Player m := Sum.inl 1
  let w : Player m := Sum.inl 2
  let A := link e u v (by simp [u,v])
  let B := link e v w (by simp [v,w])
  let C := link e w u (by simp [w,u])
  let D := fun k : Fin m => link e (Sum.inr (k,false)) (Sum.inr (k,true)) (by simp)
  have hD : Function.Injective D := by
    intro k l h
    have hmem : e (Sum.inr (k,false)) ∈ (D k).val := by simp [D, mem_link]
    rw [h] at hmem
    simpa [D, mem_link] using hmem
  let P := Finset.univ.image D
  have noLeft (a : Fin 3) (d : Die n) (hd : e (Sum.inl a) ∈ d.val) : d ∉ P := by
    intro hin
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hin
    simp [D,mem_link] at hd
  have hAB : A ≠ B := by
    intro h
    have t : e u ∈ A.val := by simp [A,mem_link]
    rw [h] at t
    simp [B,mem_link,u,v,w] at t
  have hAC : A ≠ C := by
    intro h
    have t : e v ∈ A.val := by simp [A,mem_link]
    rw [h] at t
    simp [C,mem_link,u,v,w] at t
  have hBC : B ≠ C := by
    intro h
    have t : e v ∈ B.val := by simp [B,mem_link]
    rw [h] at t
    simp [C,mem_link,u,v,w] at t
  refine ⟨⟨A,B,C,P,hAB,hAC,hBC,
    noLeft 0 A (by simp [A,mem_link,u]),
    noLeft 1 B (by simp [B,mem_link,v]),
    noLeft 2 C (by simp [C,mem_link,w]),
    by simp [P, Finset.card_image_of_injective _ hD], ?_⟩⟩
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  rcases j with z | ⟨k,b⟩
  · right
    fin_cases z <;> simp [A,B,C,mem_link,u,v,w]
  · left
    refine ⟨D k,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩,?_⟩
    cases b <;> simp [D,mem_link]

namespace Blocks

variable (b : Blocks n m)

def box (X Y Z W : Set unitInterval) : Set (Die n → unitInterval) :=
  {u | u b.A ∈ X ∧ u b.B ∈ Y ∧ u b.C ∈ Z ∧ ∀ d ∈ b.P, u d ∈ W}

lemma box_meas {X Y Z W : Set unitInterval} (hx : MeasurableSet X)
    (hy : MeasurableSet Y) (hz : MeasurableSet Z) (hw : MeasurableSet W) :
    MeasurableSet (b.box X Y Z W) := by
  exact (hx.preimage (measurable_pi_apply b.A)).inter
    ((hy.preimage (measurable_pi_apply b.B)).inter
      ((hz.preimage (measurable_pi_apply b.C)).inter
        (MeasurableSet.pi b.P.countable_toSet (fun _ _ => hw))))

lemma box_prob (X Y Z W : Set unitInterval) :
    (diceLaw n).real (b.box X Y Z W) =
      volume.real X * (volume.real Y * (volume.real Z * volume.real W ^ m)) := by
  let s := insert b.A (insert b.B (insert b.C b.P))
  let f : Die n → Set unitInterval :=
    fun d => if d = b.A then X else if d = b.B then Y else if d = b.C then Z else W
  have h : ∀ d ∈ b.P, f d = W := by
    intro d hd
    have h1 : d ≠ b.A := by rintro rfl; exact b.hA hd
    have h2 : d ≠ b.B := by rintro rfl; exact b.hB hd
    have h3 : d ≠ b.C := by rintro rfl; exact b.hC hd
    simp [f,h1,h2,h3]
  have heq : b.box X Y Z W = (s : Set (Die n)).pi f := by
    ext u
    simp only [box,Set.mem_ofPred_eq,Set.mem_pi,Finset.mem_coe,s,Finset.forall_mem_insert]
    rw [show f b.A = X by simp [f],show f b.B = Y by simp [f,b.hAB.symm],
      show f b.C = Z by simp [f,b.hAC.symm,b.hBC.symm]]
    have he : (∀ d ∈ b.P, u d ∈ f d) ↔ (∀ d ∈ b.P, u d ∈ W) := by
      apply forall_congr'
      intro d
      apply forall_congr'
      intro hd
      rw [h d hd]
    rw [he]
  have hp : ∏ d ∈ b.P, (volume.real (f d)) = (volume.real W)^m := by
    calc
      _ = ∏ _d ∈ b.P, volume.real W := by
        apply Finset.prod_congr rfl
        intro d hd
        rw [h d hd]
      _ = _ := by rw [Finset.prod_const,b.hcard]
  rw [heq,measureReal_def]
  unfold diceLaw
  rw [Measure.pi_pi_finset, ENNReal.toReal_prod]
  change ∏ d ∈ s, volume.real (f d) = _
  rw [show s = insert b.A (insert b.B (insert b.C b.P)) from rfl,
      Finset.prod_insert (by simp [b.hAB,b.hAC,b.hA]),
      Finset.prod_insert (by simp [b.hBC,b.hB]),Finset.prod_insert b.hC,hp]
  simp [f,b.hAB.symm,b.hAC.symm,b.hBC.symm]

/-- Only restrictions to incident dice occur here. -/
def accept (x p : unitInterval) (i : Fin n) (r : SeenDie n i → unitInterval) : Prop :=
  ∀ d, ((d.val = b.A ∨ d.val = b.B ∨ d.val = b.C) → r d ≤ x) ∧
    (d.val ∈ b.P → r d ≤ p)

noncomputable def play (x p : unitInterval) : Profile n := by
  classical
  exact fun i r => if b.accept x p i r then 1 else 0

theorem play_meas (x p : unitInterval) (i : Fin n) : Measurable (b.play x p i) := by
  classical
  apply Measurable.ite _ measurable_const measurable_const
  unfold accept
  simp only [Set.ofPred_forall,Set.ofPred_and]
  refine MeasurableSet.iInter fun d => MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun _ => (measurableSet_Iic (a := x)).preimage (measurable_pi_apply d)
  · exact MeasurableSet.iInter fun _ => (measurableSet_Iic (a := p)).preimage (measurable_pi_apply d)

lemma all_heads {x p : unitInterval} {u : Die n → unitInterval}
    (hu : u ∈ b.box (Set.Iic x) (Set.Iic x) (Set.Iic x) (Set.Iic p)) (i : Fin n) :
    b.play x p i (fun d => u d.val) = 1 := by
  classical
  rcases hu with ⟨hA,hB,hC,hP⟩
  change (if b.accept x p i (fun d => u d.val) then (1 : unitInterval) else 0) = 1
  apply if_pos
  intro d
  constructor
  · intro h
    change u d.val ≤ x
    rcases h with h | h | h
    · rw [h]; exact hA
    · rw [h]; exact hB
    · rw [h]; exact hC
  · exact hP d.val

lemma all_tails {x p : unitInterval} {u : Die n → unitInterval}
    (h : (x < u b.A ∧ x < u b.B) ∨ (x < u b.B ∧ x < u b.C) ∨
      (x < u b.A ∧ x < u b.C)) (hP : ∀ d ∈ b.P, p < u d) (i : Fin n) :
    b.play x p i (fun d => u d.val) = 0 := by
  classical
  change (if b.accept x p i (fun d => u d.val) then (1 : unitInterval) else 0) = 0
  apply if_neg
  intro ha
  have a (t : i ∈ b.A.val) : ¬x < u b.A := not_lt.mpr ((ha ⟨b.A,t⟩).1 (.inl rfl))
  have c (t : i ∈ b.B.val) : ¬x < u b.B := not_lt.mpr ((ha ⟨b.B,t⟩).1 (.inr (.inl rfl)))
  have d (t : i ∈ b.C.val) : ¬x < u b.C := not_lt.mpr ((ha ⟨b.C,t⟩).1 (.inr (.inr rfl)))
  rcases b.cover i with ⟨j,hj,hi⟩ | ⟨ha',hb'⟩ | ⟨hb',hc'⟩ | ⟨ha',hc'⟩
  · exact (not_lt.mpr ((ha ⟨j,hi⟩).2 hj)) (hP j hj)
  · exact h.elim (fun k => a ha' k.1) (fun k => k.elim (fun l => c hb' l.1) (fun l => a ha' l.1))
  · exact h.elim (fun k => c hb' k.2) (fun k => k.elim (fun l => c hb' l.1) (fun l => d hc' l.2))
  · exact h.elim (fun k => a ha' k.1) (fun k => k.elim (fun l => d hc' l.2) (fun l => a ha' l.1))

/-- A common probability estimate for the two colours. -/
lemma integral_lower {g : (Die n → unitInterval) → ℝ}
    (hg : Measurable g) (hg0 : ∀ u, 0 ≤ g u) (hg1 : ∀ u, g u ≤ 1)
    {s : Set (Die n → unitInterval)} (hs : MeasurableSet s)
    (h : ∀ u ∈ s, g u = 1) :
    (diceLaw n).real s ≤ ∫ u, g u ∂diceLaw n := by
  have : IsProbabilityMeasure (diceLaw n) := by unfold diceLaw; infer_instance
  have hgi : Integrable g (diceLaw n) := by
    refine (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (hg0 u)]
    exact hg1 u
  rw [← integral_indicator_one hs]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => ?_) hgi
    (Filter.Eventually.of_forall fun u => ?_)
  · by_cases hu : u ∈ s <;> simp [Set.indicator,hu]
  · by_cases hu : u ∈ s
    · simp [Set.indicator,hu,h u hu]
    · simpa [Set.indicator,hu] using hg0 u

lemma meas_eval (x p : unitInterval) (i : Fin n) :
    Measurable (fun u : Die n → unitInterval =>
      (b.play x p i (fun d => u d.val) : ℝ)) :=
  measurable_subtype_coe.comp ((b.play_meas x p i).comp
    (measurable_pi_lambda _ fun d => measurable_pi_apply d.val))

lemma heads_lower (x p : unitInterval) :
    (x:ℝ)^3 * (p:ℝ)^m ≤ probAllHeads (b.play x p) := by
  have h := b.box_meas (measurableSet_Iic (a := x)) (measurableSet_Iic (a := x))
    (measurableSet_Iic (a := x)) (measurableSet_Iic (a := p))
  have hh : (diceLaw n).real (b.box (Set.Iic x) (Set.Iic x) (Set.Iic x) (Set.Iic p))
      ≤ probAllHeads (b.play x p) := by
    unfold probAllHeads
    refine integral_lower (Finset.measurable_prod _ (fun i _ => b.meas_eval x p i)) ?_ ?_ h ?_
    · exact fun u => Finset.prod_nonneg (fun i _ => (b.play x p i (fun d => u d.val)).property.1)
    · exact fun u => Finset.prod_le_one
        (fun i _ => (b.play x p i (fun d => u d.val)).property.1)
        (fun i _ => (b.play x p i (fun d => u d.val)).property.2)
    · intro u hu
      apply Finset.prod_eq_one
      intro i _
      rw [b.all_heads hu i]
      rfl
  rw [b.box_prob] at hh
  simp only [measureReal_def,unitInterval.volume_Iic,ENNReal.toReal_ofReal x.property.1,
    ENNReal.toReal_ofReal p.property.1] at hh
  convert hh using 1
  ring

lemma tails_lower (x p : unitInterval) :
    (1-(x:ℝ))^2 * (1+2*(x:ℝ)) * (1-(p:ℝ))^m ≤ probAllTails (b.play x p) := by
  let L := Set.Iic x
  let R := Set.Ioi x
  let Q := Set.Ioi p
  let S := b.box R R Set.univ Q
  let T := b.box L R R Q
  let U := b.box R L R Q
  have hL : MeasurableSet L := measurableSet_Iic
  have hR : MeasurableSet R := measurableSet_Ioi
  have hQ : MeasurableSet Q := measurableSet_Ioi
  have hS : MeasurableSet S := b.box_meas hR hR MeasurableSet.univ hQ
  have hT : MeasurableSet T := b.box_meas hL hR hR hQ
  have hU : MeasurableSet U := b.box_meas hR hL hR hQ
  have hd : Disjoint S (T ∪ U) := by
    apply Set.disjoint_left.mpr
    rintro u ⟨ha,hb,_⟩ (ht | hu)
    · exact (not_lt.mpr (show u b.A ≤ x from ht.1)) ha
    · exact (not_lt.mpr (show u b.B ≤ x from hu.2.1)) hb
  have hd' : Disjoint T U := by
    apply Set.disjoint_left.mpr
    intro u ht hu
    exact (not_lt.mpr (show u b.A ≤ x from ht.1)) hu.1
  have : IsProbabilityMeasure (diceLaw n) := by unfold diceLaw; infer_instance
  have ht : (diceLaw n).real (S ∪ (T ∪ U)) ≤ probAllTails (b.play x p) := by
    unfold probAllTails
    refine integral_lower (Finset.measurable_prod _
      (fun i _ => measurable_const.sub (b.meas_eval x p i))) ?_ ?_ (hS.union (hT.union hU)) ?_
    · exact fun u => Finset.prod_nonneg (fun i _ =>
        sub_nonneg.mpr (b.play x p i (fun d => u d.val)).property.2)
    · exact fun u => Finset.prod_le_one
        (fun i _ => sub_nonneg.mpr (b.play x p i (fun d => u d.val)).property.2)
        (fun i _ => sub_le_self 1 (b.play x p i (fun d => u d.val)).property.1)
    · intro u hu
      apply Finset.prod_eq_one
      intro i _
      have hzero : b.play x p i (fun d => u d.val) = 0 := by
        rcases hu with hs | ht | hu
        · exact b.all_tails (.inl ⟨hs.1,hs.2.1⟩) hs.2.2.2 i
        · exact b.all_tails (.inr (.inl ⟨ht.2.1,ht.2.2.1⟩)) ht.2.2.2 i
        · exact b.all_tails (.inr (.inr ⟨hu.1,hu.2.2.1⟩)) hu.2.2.2 i
      change 1-(b.play x p i (fun d => u d.val) : ℝ) = 1
      rw [hzero]
      change 1-(0:ℝ) = 1
      ring
  rw [measureReal_union hd (hT.union hU), measureReal_union hd' hU] at ht
  unfold S T U L R Q at ht
  rw [b.box_prob,b.box_prob,b.box_prob,probReal_univ] at ht
  simp only [measureReal_def,unitInterval.volume_Iic,unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal x.property.1,ENNReal.toReal_ofReal (sub_nonneg.mpr x.property.2),
    ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2)] at ht
  convert ht using 1
  ring

end Blocks

lemma payoffs_bounded (n : ℕ) :
    BddAbove {v | ∃ f : Profile n, (∀ i, Measurable (f i)) ∧
      v = min (probAllHeads f) (probAllTails f)} := by
  have : IsProbabilityMeasure (diceLaw n) := by unfold diceLaw; infer_instance
  refine ⟨1,?_⟩
  rintro _ ⟨f,_,rfl⟩
  apply le_trans (min_le_left _ _)
  unfold probAllHeads
  calc
    _ ≤ ∫ _u, (1:ℝ) ∂diceLaw n := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => ?_)
        (integrable_const _) (Filter.Eventually.of_forall fun u => ?_)
      · exact Finset.prod_nonneg (fun i _ => (f i (fun d => u d.val)).property.1)
      · exact Finset.prod_le_one (fun i _ => (f i (fun d => u d.val)).property.1)
          (fun i _ => (f i (fun d => u d.val)).property.2)
    _ = 1 := by rw [integral_const,probReal_univ,one_smul]

theorem group_pairs_lower (hn : n = 3 + 2*m) : value n ∈ upperBounds (groupPairsValues m) := by
  obtain ⟨b⟩ := blocks_exist hn
  rintro _ ⟨a,ha,p,hp,rfl⟩
  let x : unitInterval := ⟨1-a,sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩
  let q : unitInterval := ⟨p,hp⟩
  refine le_trans (b := min (probAllHeads (b.play x q)) (probAllTails (b.play x q)))
    (min_le_min (b.heads_lower x q) ?_)
    (le_csSup (payoffs_bounded n) ⟨b.play x q,b.play_meas x q,rfl⟩)
  have h := b.tails_lower x q
  change (1-(1-a))^2 * (1+2*(1-a)) * (1-p)^m ≤ _ at h
  rw [show (1-(1-a))^2 * (1+2*(1-a)) = 3*a^2-2*a^3 by ring] at h
  exact h

theorem main_lower : ∀ n : ℕ, Odd n → 5 ≤ n →
    value n ∈ upperBounds (groupPairsValues ((n-3)/2)) := by
  rintro n ⟨k,hk⟩ hn
  exact group_pairs_lower (by omega)

/-- The exact outstanding direction is a single universal inequality on profiles. -/
theorem remaining_iff {r : ℝ} (hn : Odd n) (h5 : 5 ≤ n)
    (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hb : headScore ((n-3)/2) r (pairBias r) = tailScore ((n-3)/2) r (pairBias r)) :
    IsGreatest (groupPairsValues ((n-3)/2)) (value n) ↔
      ∀ f : Profile n, (∀ i, Measurable (f i)) →
      min (probAllHeads f) (probAllTails f) ≤ headScore ((n-3)/2) r (pairBias r) := by
  let m := (n-3)/2
  have hm : 0 < m := by unfold m; omega
  have hmax : IsGreatest (groupPairsValues m) (headScore m r (pairBias r)) := by
    refine ⟨?_,?_⟩
    · refine ⟨1-r,⟨sub_nonneg.mpr hr.2.le,sub_le_self _ hr.1.le⟩,
        pairBias r,Set.Ioo_subset_Icc_self (bias_range hr),?_⟩
      rw [show 1-(1-r) = r by ring, show 3*(1-r)^2-2*(1-r)^3 = (1-r)^2*(1+2*r) by ring]
      change headScore ((n-3)/2) r (pairBias r) =
        min (headScore ((n-3)/2) r (pairBias r)) (tailScore ((n-3)/2) r (pairBias r))
      rw [hb,min_self]
    · rintro _ ⟨a,ha,p,hp,rfl⟩
      have h := balanced_dominates hm hr rfl hb
        (x := 1-a) ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩ hp
      unfold headScore tailScore at h
      rw [show (1-(1-a))^2*(1+2*(1-a))=3*a^2-2*a^3 by ring] at h
      exact h
  constructor
  · intro hg f hf
    exact (le_csSup (payoffs_bounded n) ⟨f,hf,rfl⟩).trans (hmax.2 hg.1)
  · intro hall
    have hle : value n ≤ headScore m r (pairBias r) := by
      apply csSup_le
      · exact ⟨_,fun _ _ => (0 : unitInterval),fun _ => measurable_const,rfl⟩
      · rintro _ ⟨f,hf,rfl⟩
        exact hall f hf
    have he : value n = headScore m r (pairBias r) :=
      le_antisymm hle (main_lower n hn h5 hmax.1)
    rw [he]
    exact hmax


end OMA.S_matching_pennies_pairwise_shared_dice
