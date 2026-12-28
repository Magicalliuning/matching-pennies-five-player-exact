import PairBand
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wedge
noncomputable section

def strength (p : Bias) (t : Tab) (i j : Player) :=
  cylinder t p i true {j} * cylinder t p i false {j}
def Arrow (p : Bias) (t : Tab) (i j : Player) : Prop :=
  i ≠ j ∧ Four.lo ≤ strength p t i j

variable {p : Bias} {t : Tab} {i j k : Player}

lemma dose_level (p : Bias) (ht : Admissible t) (i j : Player) :
    strength p t i j = (sig p ht i (spoke i j) true).level := by
  unfold strength
  rw [single_cylinder,single_cylinder]
  simp only [Signal.level,sig,prob,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte]
  ring

lemma spoke_symm (h : i ≠ j) : spoke j i = spoke i j := by
  apply Subtype.ext
  simp [spoke,h,h.symm,Finset.pair_comm]

lemma add_marks {A B m : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (_hm : 0 ≤ m) (hm' : m ≤ 1/2)
    (he : A+B ≤ 2-2*m+2*m^2) (hA : A ≤ 2*m) : A*B ≤ 16/27 := by
  rcases le_total m (3/8) with h|h
  · have hu : 0 ≤ (2*m-A)*(2-4*m+2*m^2-A) := by
      refine mul_nonneg (sub_nonneg.mpr hA) ?_
      linarith only [hA,h,sq_nonneg (m-3/8)]
    linarith only [hu,mul_le_mul_of_nonneg_left he ha,
      mul_nonneg (sq_nonneg (3*m-1)) (show 0 ≤ 4-3*m by linarith)]
  · have ht : A+B ≤ 49/32 := by
      linarith only [he,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 5/8-m by linarith)]
    linarith only [pow_le_pow_left₀ (add_nonneg ha hb) ht 2,sq_nonneg (A-B)]

lemma marks_bound {A B x y : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hx : A ≤ x+y) (hy : B ≤ (1-x)+(1-y)) (hs : A+B ≤ 2-(x+y)+2*(x*y)) :
    A*B ≤ 16/27 := by
  rcases le_total (x+y) 1 with h|h
  · apply add_marks ha hb (m:=(x+y)/2) (by linarith) (by linarith) _ (by linarith)
    linarith only [hs,sq_nonneg (x-y)]
  · rw [mul_comm]
    apply add_marks hb ha (m:=1-(x+y)/2) (by linarith) (by linarith) _ (by linarith)
    linarith only [hs,sq_nonneg (x-y)]

lemma one_mark (t : Tab) (i j k : Player) (z : Roll) :
    event t i true {j} z + event t i true {k} z +
        (event t i false {j} z + event t i false {k} z) ≤
    2-(lamp (spoke i j) true z + lamp (spoke i k) true z)+
      2*(lamp (spoke i j) true z * lamp (spoke i k) true z) := by
  have he := (output t i z).property
  cases h : z (spoke i j) <;> cases h' : z (spoke i k) <;>
    simp [event,lamp,h,h',face] <;> linarith [he.1,he.2]

lemma marks (t : Tab) (p : Bias) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (cylinder t p i true {j} + cylinder t p i true {k}) *
    (cylinder t p i false {j} + cylinder t p i false {k}) ≤ 16/27 := by
  have hj : j ∈ nbrs i := by simp [nbrs,hij.symm]
  have hk : k ∈ nbrs i := by simp [nbrs,hik.symm]
  have hne : spoke i j ≠ spoke i k := fun h => hjk (spoke_unique hj hk h)
  have hu := avg_mono p (one_mark t i j k)
  have hprod := (lamp_uses (spoke i j) true).indep (lamp_uses (spoke i k) true)
    (by simp [hne]) p
  rw [avg_add,avg_add,avg_add,avg_add,avg_sub,avg_const,avg_add,avg_left,hprod,lamp_mass,lamp_mass] at hu
  have h1 (l : Player) (hl : l ∈ nbrs i) (b : Bool) :
      cylinder t p i b {l} ≤ prob (p (spoke i l)) b := by
    simpa [comparison] using (cyl_range t p b (Finset.singleton_subset_iff.mpr hl)).2
  apply marks_bound (add_nonneg (Tilt.cyl_nn _ _ _ _ _) (Tilt.cyl_nn _ _ _ _ _))
    (add_nonneg (Tilt.cyl_nn _ _ _ _ _) (Tilt.cyl_nn _ _ _ _ _))
    (add_le_add (h1 j hj true) (h1 k hk true)) _ hu
  exact add_le_add (h1 j hj false) (h1 k hk false)

lemma mark_contra {a b c d : ℝ} (h1 : Four.hi < a*b) (h2 : Four.lo ≤ c*d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : (a+c)*(b+d) ≤ 16/27) : False := by
  unfold Four.hi at h1
  unfold Four.lo at h2
  have h3 : 3/10 ≤ a*d+c*b := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [mul_le_mul h1.le h2 (by norm_num) (mul_nonneg ha hb),sq_nonneg (a*d-c*b)]
  linarith only [h1,h2,h3,hu]

lemma unique_arrow (hij : i ≠ j) (hh : Four.hi < strength p t i j)
    (hk : Arrow p t i k) : k = j := by
  by_contra hne
  exact mark_contra hh hk.2 (Tilt.cyl_nn _ _ _ _ _) (Tilt.cyl_nn _ _ _ _ _)
    (Tilt.cyl_nn _ _ _ _ _) (Tilt.cyl_nn _ _ _ _ _) (marks t p hij hk.1 (Ne.symm hne))

lemma Arrow.path_cap {r : Triangle} (ht : Admissible t)
    (ha : Arrow p t r.i r.j) (hb : Arrow p t r.j r.k) :
    64 * lossSq t p r.team ≤ 9/16 := by
  have h1 := ha.2
  have h2 := hb.2
  rw [dose_level p ht] at h1 h2
  exact r.wedge75 ht p h1 h2

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
