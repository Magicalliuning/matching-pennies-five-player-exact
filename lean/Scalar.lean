import Mathlib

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

#print axioms benchmark_max

end OMA.S_matching_pennies_pairwise_shared_dice
