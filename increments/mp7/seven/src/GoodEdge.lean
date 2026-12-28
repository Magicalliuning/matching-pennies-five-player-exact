import WideBand
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wedge
noncomputable section
variable {p : Bias} {t : Tab} {i j k l : Player}

def GoodEdge (p : Bias) (t : Tab) (i j : Player) : Prop :=
  Lead p t i j ∧ Wide.bar < 16*lossSq t p {i,j}

lemma Lead.level (h : Lead p t i j) (ht : Admissible t) :
    Wide.lo < strength p t i j := by
  have hu := h.2
  rw [as_cost p ht] at hu
  rw [dose_level p ht]
  exact hu.trans_le (Signal.level_cost _)

theorem GoodEdge.heavy (h : GoodEdge p t i j) (ht : Admissible t) :
    Wide.hi < strength p t i j ∧ Wide.hi < strength p t j i := by
  have he := h.2
  rw [sq_pair h.1.1 ht] at he
  have hl := h.1.level ht
  rw [dose_level p ht] at hl
  rw [dose_level p ht,dose_level p ht]
  exact Signal.wide_both _ _ (by simp [sig,spoke_symm h.1.1]) he hl.le

lemma lead_heavy (ht : Admissible t) (hne : i ≠ j) (h : Wide.hi < strength p t i j) :
    Lead p t i j := by
  rw [dose_level p ht] at h
  refine ⟨hne,?_⟩
  rw [as_cost p ht]
  let u := sig p ht i (spoke i j) true
  change 1/8 < u.cost
  by_contra! hn
  have hh := pow_le_pow_left₀ (add_nonneg (by norm_num : (0:ℝ)≤1/4) u.cost_nn)
    (add_le_add_right hn (1/4:ℝ)) 2
  exact h.not_ge (u.level_bound.trans (hh.trans (by norm_num [Wide.hi])))

theorem GoodEdge.flip (h : GoodEdge p t i j) (ht : Admissible t) : GoodEdge p t j i :=
  ⟨lead_heavy ht h.1.1.symm (h.heavy ht).2,by rw [Finset.pair_comm];exact h.2⟩

lemma crowded {a b c d : ℝ} (h1 : Wide.hi < a*b) (h2 : Wide.lo < c*d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : (a+c)*(b+d) ≤ 16/27) : False := by
  unfold Wide.hi at h1
  unfold Wide.lo at h2
  have h3 : 59/200 ≤ a*d+c*b := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [mul_le_mul h1.le h2.le (by norm_num) (mul_nonneg ha hb),sq_nonneg (a*d-c*b)]
  linarith only [h1,h2,h3,hu]

theorem GoodEdge.only (h : GoodEdge p t i j) (ht : Admissible t) (hk : Lead p t i k) :
    k=j := by
  by_contra hn
  exact crowded (h.heavy ht).1 (hk.level ht) (Tilt.cyl_nn _ _ _ _ _) (Tilt.cyl_nn _ _ _ _ _)
    (Tilt.cyl_nn _ _ _ _ _) (Tilt.cyl_nn _ _ _ _ _) (marks t p h.1.1 hk.1 (Ne.symm hn))

theorem GoodEdge.third (h : GoodEdge p t i j) (ht : Admissible t) (b : Bool) :
    PairOK t p b {i,j} :=
  pair_moment_of_arrow ht ⟨h.1.1,(show Four.lo ≤ Wide.hi by
    norm_num [Four.lo,Wide.hi]).trans (h.heavy ht).1.le⟩
    (lt_trans (by norm_num [Four.tau,Wide.bar]) h.2) b

theorem Rising.intersect (h : Rising p t) (hij : Lead p t i j) (hkl : Lead p t k l)
    (h1 : ¬ GoodEdge p t i j) (h2 : ¬ GoodEdge p t k l) :
    ¬Disjoint ({i,j} : Team) ({k,l} : Team) := by
  intro hd
  have ha : 4^({i,j} : Team).card*lossSq t p {i,j} ≤ Wide.bar := by
    rw [show ({i,j} : Team).card=2 by simp [hij.1],show (4:ℝ)^2=16 by norm_num]
    exact le_of_not_gt (fun he => h1 ⟨hij,he⟩)
  have hb : 4^({k,l} : Team).card*lossSq t p {k,l} ≤ Wide.bar := by
    rw [show ({k,l} : Team).card=2 by simp [hkl.1],show (4:ℝ)^2=16 by norm_num]
    exact le_of_not_gt (fun he => h2 ⟨hkl,he⟩)
  have he := (two_groups t p hd).trans (mul_le_mul ha hb
    (mul_nonneg (by positivity) (loss_nn _ _ _)) (by norm_num [Wide.bar]))
  rw [←sq] at he
  exact not_lt.mpr he (pow_lt_pow_left₀ h (by norm_num) (by decide : 2 ≠ 0))

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
