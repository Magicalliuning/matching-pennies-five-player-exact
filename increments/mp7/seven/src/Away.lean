import Square
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t : Tab} {s : ThreeAway}

def side (r : ℝ) (b : Bool) := if b then r else 1-r
lemma side_pos {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) (b : Bool) : 0 < side r b := by
  cases b
  · exact sub_pos.mpr hr.2
  · exact hr.1

def wgt (t : Tab) (p : Bias) (G : Team) (r : ℝ) :=
  4*r*(1-r)*ms p (shield t p G r)

def coverWeight (s : ThreeAway) (t : Tab) (p : Bias) (x y z : ℝ) (u : Roll) :=
  shield t p s.first x u * shield t p s.second y u * shield t p s.third z u

lemma shield_ge {r : ℝ} (ht : Tab) (p : Bias) (G : Team) (b : Bool) (u : Roll) :
    block ht p b G u / side r b ≤ shield ht p G r u := by
  cases b
  · exact le_max_right _ _
  · exact le_max_left _ _

lemma shield_nn (t : Tab) (p : Bias) (G : Team) {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (u : Roll) : 0 ≤ shield t p G r u :=
  (div_nonneg (block_range t p true G u).1 (side_pos hr true).le).trans (shield_ge _ _ _ _ _)

lemma weighted_col (s : ThreeAway) (t : Tab) (p : Bias)
    {x y z : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (b : Bool) :
    winMass t b p / (side x b * side y b * side z b) ≤
    avg p (fun u => coverWeight s t p x y z u * raw t b s.last u) := by
  rw [three_away_payoff,div_eq_mul_inv,← avg_right]
  apply avg_mono
  intro u
  rw [mul_right_comm _ (raw _ _ _ _),← div_eq_mul_inv,← div_mul_div_comm,
    ← div_mul_div_comm]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => (face_range _ _).1)
  exact mul_le_mul (mul_le_mul (shield_ge _ _ _ b _) (shield_ge _ _ _ b _)
    (div_nonneg (block_range _ _ _ _ _).1 (side_pos hy b).le) (shield_nn _ _ _ hx _))
    (shield_ge _ _ _ b _) (div_nonneg (block_range _ _ _ _ _).1 (side_pos hz b).le)
      (mul_nonneg (shield_nn _ _ _ hx _) (shield_nn _ _ _ hy _))

lemma weighted_sum (s : ThreeAway) (t : Tab) (p : Bias) (hn : s.last.Nonempty)
    {x y z : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    headPoly p t / (x*y*z) + tailPoly p t / ((1-x)*(1-y)*(1-z)) ≤
    avg p (coverWeight s t p x y z) := by
  have h1 := weighted_col s t p hx hy hz true
  have h2 := weighted_col s t p hx hy hz false
  refine (add_le_add h1 h2).trans ?_
  rw [← avg_add]
  apply avg_mono
  intro u
  have hp : 0 ≤ coverWeight s t p x y z u :=
    mul_nonneg (mul_nonneg (shield_nn _ _ _ hx _) (shield_nn _ _ _ hy _)) (shield_nn _ _ _ hz _)
  rw [← mul_add]
  exact mul_le_of_le_one_right hp (raw_sum t hn u)

lemma sum_am {a b x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 < x) (hy : 0 < y)
    (h : a/x + b/y ≤ z) : 4*(a*b) ≤ x*y*z^2 := by
  have hs := pow_le_pow_left₀ (add_nonneg (div_nonneg ha hx.le) (div_nonneg hb hy.le)) h 2
  field_simp at hs
  apply le_of_mul_le_mul_left _ (mul_pos hx hy)
  nlinarith only [hs,sq_nonneg (a*y-b*x)]

theorem away_product (s : ThreeAway) (t : Tab) (p : Bias) (hn : s.last.Nonempty)
    {x y z : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    256 * (headPoly p t * tailPoly p t) ≤
      wgt t p s.first x * wgt t p s.second y * wgt t p s.third z := by
  have hp := mul_pos (mul_pos hx.1 hy.1) hz.1
  have hq := mul_pos (mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)) (sub_pos.mpr hz.2)
  have hb : 4 * (headPoly p t * tailPoly p t) ≤
      x*y*z*((1-x)*(1-y)*(1-z))*(avg p (coverWeight s t p x y z))^2 :=
    sum_am (win_nonneg t true p) (win_nonneg t false p) hp hq (weighted_sum s t p hn hx hy hz)
  have hs := triple_sq (dep_groups s.fg s.fl s.gl (shield_seen t p s.first x)
    (shield_seen t p s.second y) (shield_seen t p s.third z)) p
  have hu := hb.trans (mul_le_mul_of_nonneg_left hs (mul_pos hp hq).le)
  unfold wgt
  linarith only [hu]

lemma wgt_nn (t : Tab) (p : Bias) (G : Team) {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    0 ≤ wgt t p G x :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx.1.le) (sub_nonneg.mpr hx.2.le)) (ms_nn _ _)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
