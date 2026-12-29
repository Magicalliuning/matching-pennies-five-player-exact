import InfoPinsker

/-! Eliminate the unknown common weight in the one-pair divergence
inequality. All the edge marginals enter one quadratic expression. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Information
open BinaryReduction BinaryReduction.Rigidity SignedPair
noncomputable section
variable {s r X Y : ℝ} {n : ℕ} {p : Die n → I} {P Q : Outcome n → ℝ}
  {S : Finset (Fin n)} {t : Table n}

lemma binary_eq {f : Bool → ℝ} (hf : Law f) : binaryLaw (f true)=f := by
  have ht := hf.total
  rw [Fintype.sum_bool] at ht
  funext b
  cases b
  · change 1-f true=f false
    linarith only [ht]
  rfl

lemma edge_kl (hp : Law P) (hq : Law Q) (ha : Supported P (mass p))
    (hb : Supported Q (mass p)) (hs : s∈Set.Icc (0:ℝ) 1) (e : Die n) :
    2*(mix s (marginal P e true) (marginal Q e true)-(p e:ℝ))^2 ≤
      kl (mixLaw (marginal P e) (marginal Q e) s) (prob (p e)) := by
  let Z := mixLaw (marginal P e) (marginal Q e) s
  have hl : Law Z := (marginals hp e).mix (marginals hq e) hs
  have hu : Supported Z (prob (p e)) := by
    intro b h
    rcases (marginal_nn hp e b).eq_or_lt with h1|h1
    · rcases (marginal_nn hq e b).eq_or_lt with h2|h2
      · simp [Z,mixLaw,mix,←h1,←h2] at h
      exact leg_support hq hb e b h2
    exact leg_support hp ha e b h1
  have hh : Supported (binaryLaw (Z true)) (binaryLaw (p e)) := by
    rw [binary_eq hl]
    exact hu
  have ht := pinsker ⟨hl.nn true,atom hl true⟩ (p e).property hh
  rw [binary_eq hl] at ht
  exact ht

def gap (p : Die n → I) (P Q : Outcome n → ℝ) (r : ℝ) (e : Die n) :=
  mix r (marginal P e true) (marginal Q e true)-(p e:ℝ)

def contrast (P Q : Outcome n → ℝ) (e : Die n) :=
  marginal P e true-marginal Q e true

def norm (a : Die n → ℝ) := ∑ e, a e ^ 2
def dot (a b : Die n → ℝ) := ∑ e, a e*b e
def det (a b : Die n → ℝ) := norm a*(1+norm b)-dot a b^2

lemma norm_nonneg (a : Die n → ℝ) : 0≤norm a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma det_lower (a b : Die n → ℝ) : norm a≤det a b := by
  have hh : dot a b^2≤norm a*norm b := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  unfold det
  linarith only [hh]

lemma expand (p : Die n → I) (P Q : Outcome n → ℝ) (s r : ℝ) :
    norm (gap p P Q s)=norm (gap p P Q r)+2*(s-r)*dot (gap p P Q r) (contrast P Q)+
      (s-r)^2*norm (contrast P Q) := by
  unfold norm dot
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  unfold gap contrast mix
  ring

lemma project (p : Die n → I) (P Q : Outcome n → ℝ) (s r : ℝ) :
    det (gap p P Q r) (contrast P Q)≤
      (1+norm (contrast P Q))*((s-r)^2+norm (gap p P Q s)) := by
  rw [expand p P Q s r]
  unfold det
  linarith only [sq_nonneg ((1+norm (contrast P Q))*(s-r)+
    dot (gap p P Q r) (contrast P Q))]

lemma floor_kl (hp : Law P) (hq : Law Q) (ha : Supported P (mass p))
    (hb : Supported Q (mass p)) (hs : s∈Set.Icc (0:ℝ) 1) (hr : r∈Set.Ioo (0:ℝ) 1) :
    2*((s-r)^2+norm (gap p P Q s))≤
      kl (binaryLaw s) (binaryLaw r) + rebate p P Q s := by
  rw [mul_add]
  apply add_le_add
  · apply pinsker hs (Set.Ioo_subset_Icc_self hr)
    intro b _
    cases b
    · exact sub_pos.mpr hr.2
    exact hr.1
  rw [norm,Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ => edge_kl hp hq ha hb hs e

lemma log_to_slack {c : ℝ} (hc : 0<c) (hx : 0<X) (hy : 0<Y) (a b : Die n → ℝ)
    (hh : 2*det a b≤(1+norm b)*(Real.log c-Real.log (X*Y/(X+Y)))) :
    2*det a b*(X*Y)≤(1+norm b)*(c*(X+Y)-X*Y) := by
  have hz := mul_pos hx hy
  have hw := add_pos hx hy
  have hu := div_pos hz hw
  have h1 := Real.log_le_sub_one_of_pos (div_pos hc hu)
  rw [Real.log_div hc.ne' hu.ne',div_div_eq_mul_div] at h1
  have ht := hh.trans (mul_le_mul_of_nonneg_left h1 (add_nonneg zero_le_one (norm_nonneg b)))
  have he := mul_le_mul_of_nonneg_right ht hz.le
  rw [mul_assoc (1+norm b),sub_mul,div_mul_cancel₀ _ hz.ne',one_mul] at he
  exact he

lemma slack_of_budget {c : ℝ} (hc : 0<c) (ht : Admissible t)
    (ha : 0<col p t S true) (hb : 0<col p t S false)
    (hB : let X := col p t S true
          let Y := col p t S false
          ∃ s∈Set.Icc (0:ℝ) 1,
            kl (binaryLaw s) (binaryLaw (Y/(X+Y))) +
              rebate p (post p t S true) (post p t S false) s ≤
                Real.log c-Real.log (X*Y/(X+Y))) :
    let H := col p t S true
    let T := col p t S false
    let A := gap p (post p t S true) (post p t S false) (T/(H+T))
    let B := contrast (post p t S true) (post p t S false)
    2*det A B*(H*T)≤(1+norm B)*(c*(H+T)-H*T) := by
  obtain ⟨s,hs,hh⟩ := hB
  have hr : col p t S false/(col p t S true+col p t S false)∈Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos hb (add_pos ha hb),(div_lt_one (add_pos ha hb)).mpr (by linarith only [ha])⟩
  obtain ⟨hp,hp',_⟩ := post_data ht ha
  obtain ⟨hq,hq',_⟩ := post_data ht hb
  have he := (floor_kl hp hq hp' hq' hs hr).trans hh
  apply log_to_slack hc ha hb
  have h := mul_le_mul_of_nonneg_left he (add_nonneg zero_le_one
    (norm_nonneg (contrast (post p t S true) (post p t S false))))
  have hs' := project p (post p t S true) (post p t S false) s
    (col p t S false/(col p t S true+col p t S false))
  linarith only [h,hs']

theorem pair_slack (hn : 2≤n) (hk : n=S.card+2) (ht : Admissible t)
    (ha : 0<col p t S true) (hb : 0<col p t S false) :
    let H := col p t S true
    let T := col p t S false
    let A := gap p (post p t S true) (post p t S false) (T/(H+T))
    let B := contrast (post p t S true) (post p t S false)
    2*det A B*(H*T)≤(1+norm B)*(value n*(H+T)-H*T) := by
  exact slack_of_budget (positive n) ht ha hb (pair_budget hn hk ht ha hb)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Information
