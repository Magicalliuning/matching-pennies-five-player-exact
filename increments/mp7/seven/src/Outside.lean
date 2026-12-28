import Arrows

/-! At the benchmark, any directed two-edge path controls every
vertex-disjoint pair. The threshold used here is slightly below the
actual lower bound, so it applies to an attained optimum as well. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wedge
noncomputable section
variable {p : Bias} {t : Tab} {i j k : Player} {r s : Triangle} {F G : Team}

lemma binary_sq {x y : ℝ} (r : ℝ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (hle : y ≤ x) : (r*x+(1-r)*y)^2 = r^2*x+(1-r^2)*y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> linarith only [hle]

lemma sq_pair_col (h : i ≠ j) (ht : Admissible t) (p : Bias) (b : Bool) :
    colSq t p {i,j} b =
      (sig p ht i (spoke i j) b).mass2 (sig p ht j (spoke i j) b) := by
  let d := spoke i j
  have he (z : Roll) : (block t p b {i,j} z)^2 =
      (prob (p d) b)^2*(reply t i d b b z * reply t j d b b z) +
      (1-(prob (p d) b)^2)*(reply t i d b (!b) z * reply t j d b (!b) z) := by
    rw [pair_reply h]
    exact binary_sq _ (binary_mul (reply_bool ht _ _ _ _ _) (reply_bool ht _ _ _ _ _))
      (binary_mul (reply_bool ht _ _ _ _ _) (reply_bool ht _ _ _ _ _))
      (mul_le_mul (reply_order ht _ _ _ _) (reply_order ht _ _ _ _)
        (face_range _ _).1 (face_range _ _).1)
  unfold colSq ms
  rw [funext he,avg_law]
  unfold d
  rw [reply_product h,reply_product h,reply_flip,reply_flip,Signal.mass2_form]
  rfl

lemma sq_pair (h : i ≠ j) (ht : Admissible t) (p : Bias) :
    16*lossSq t p {i,j} =
      (sig p ht i (spoke i j) true).joined (sig p ht j (spoke j i) true) := by
  unfold lossSq Signal.joined
  rw [spoke_symm h,sq_pair_col h ht,sq_pair_col h ht]
  have hr (l : Player) : sig p ht l (spoke i j) false = (sig p ht l (spoke i j) true).rev :=
    sig_rev p ht l _ true
  rw [hr,hr,mul_assoc]

lemma loss_nn (t : Tab) (p : Bias) (G : Team) : 0 ≤ lossSq t p G :=
  mul_nonneg (ms_nn _ _) (ms_nn _ _)

theorem two_groups (t : Tab) (p : Bias) (hd : Disjoint F G) :
    (productScore p t)^2 ≤ (4^F.card*lossSq t p F) * (4^G.card*lossSq t p G) := by
  let R := (F ∪ G)ᶜ
  have hF : Disjoint F R :=
    Finset.disjoint_left.mpr fun _ hi h => (Finset.mem_compl.mp h) (Finset.mem_union.mpr (.inl hi))
  have hG : Disjoint G R :=
    Finset.disjoint_left.mpr fun _ hi h => (Finset.mem_compl.mp h) (Finset.mem_union.mpr (.inr hi))
  let s : Split := ⟨F,G,R,hd,hF,hG,by
    ext l; simp only [Finset.mem_union, R,Finset.mem_compl, Finset.mem_univ];tauto⟩
  have he : (headPoly p t*tailPoly p t)^2 ≤ lossSq t p F*lossSq t p G*(1/4:ℝ)^R.card :=
    (split_product t p s).trans (mul_le_mul_of_nonneg_left (group_loss t p R)
      (mul_nonneg (loss_nn _ _ _) (loss_nn _ _ _)))
  have hc : F.card+G.card+R.card=7 := by
    rw [← Finset.card_union_of_disjoint hd,add_comm,Finset.card_compl_add_card];rfl
  have hpow : (128:ℝ)^2 * (1/4:ℝ)^R.card = 4^F.card*4^G.card := by
    rw [one_div,inv_pow,← div_eq_mul_inv,div_eq_iff (by positivity),← pow_add,← pow_add,hc]
    norm_num
  unfold productScore
  rw [mul_pow,mul_mul_mul_comm (4^F.card),← hpow]
  linarith only [he]

def BenchmarkSize (t : Tab) (p : Bias) := 619/1000 < productScore p t
def Chain (p : Bias) (t : Tab) (r : Triangle) :=
  Arrow p t r.i r.j ∧ Arrow p t r.j r.k

lemma Least.size {w : ℝ} (h : Least p t (value 7) w) : BenchmarkSize t p := by
  unfold BenchmarkSize productScore
  rw [h.balancedH,h.balancedT]
  linarith only [necessary_product]

lemma Triangle.team_card (r : Triangle) : r.team.card=3 := by
  simp [Triangle.team,r.ij,r.jk,r.ki.symm]

lemma Chain.complement (ht : Admissible t) (h : BenchmarkSize t p) (hr : Chain p t r)
    (hd : Disjoint r.team F) : Four.target < 4^F.card * lossSq t p F := by
  by_contra! hn
  have h0 := (two_groups t p hd).trans
    (mul_le_mul (show 4^r.team.card*lossSq t p r.team ≤ 9/16 by
      rw [r.team_card,show (4:ℝ)^3=64 by norm_num]; exact Arrow.path_cap ht hr.1 hr.2) hn
      (mul_nonneg (by positivity) (loss_nn _ _ _)) (by norm_num))
  unfold BenchmarkSize at h
  unfold Four.target at h0
  linarith only [h0,pow_lt_pow_left₀ h (by norm_num) (by decide : 2 ≠ 0)]

theorem chains_meet (ht : Admissible t) (h : BenchmarkSize t p)
    (hr : Chain p t r) (hs : Chain p t s) : ¬ Disjoint r.team s.team := by
  intro hd
  have he := Chain.complement ht h hr hd
  rw [s.team_card] at he
  unfold Four.target at he
  linarith only [he,Arrow.path_cap ht hs.1 hs.2]

theorem outside_arrow (ht : Admissible t) (h : BenchmarkSize t p)
    (hr : Chain p t r) (hi : i ∉ r.team) (hj : j ∉ r.team) (ha : Arrow p t i j) :
    Four.hi < strength p t i j ∧ Four.hi < strength p t j i := by
  have hd : Disjoint r.team ({i,j} : Team) := by
    apply Finset.disjoint_left.mpr
    intro k hk hh
    rcases (show k=i ∨ k=j by simpa using hh) with rfl|rfl
    · exact hi hk
    · exact hj hk
  have he := Chain.complement ht h hr hd
  have hx : ({i,j} : Team).card = 2 := by simp [ha.1]
  rw [hx,show (4:ℝ)^2=16 by norm_num,sq_pair ha.1 ht] at he
  have hl := ha.2
  rw [dose_level p ht i j] at hl
  rw [dose_level p ht i j,dose_level p ht j i]
  exact Signal.band_both _ _ (by simp [sig,spoke_symm ha.1]) he hl

theorem outside_reciprocal (ht : Admissible t) (h : BenchmarkSize t p)
    (hr : Chain p t r) (hi : i ∉ r.team) (hj : j ∉ r.team) (ha : Arrow p t i j) :
    Arrow p t j i ∧ (∀ k, Arrow p t i k → k=j) ∧ (∀ k, Arrow p t j k → k=i) := by
  obtain ⟨h1,h2⟩ := outside_arrow ht h hr hi hj ha
  exact ⟨⟨ha.1.symm,(show Four.lo ≤ Four.hi by norm_num [Four.lo,Four.hi]).trans h2.le⟩,
    fun _ => unique_arrow ha.1 h1,fun _ => unique_arrow ha.1.symm h2⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
