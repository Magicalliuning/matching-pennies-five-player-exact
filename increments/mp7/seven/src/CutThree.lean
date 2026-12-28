import SplitFace
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section
namespace Wire
variable {t : Tab} {p : Bias} {S : Team} {x w : ℝ} {i j : Player} {z : Roll}

def IsolatedFrom (p : Bias) (i : Player) (S : Team) :=
  i ∉ S ∧ ∀ j ∈ S, ¬Link p i j

def track (p : Bias) (t : Tab) (i : Player) (b : Bool) (z : Roll) : Kernel :=
  fun y => person t b i (patch (ports p i) z y)

lemma track_uses (p : Bias) (t : Tab) (i : Player) (b : Bool) (z : Roll) :
    Uses (ports p i) (track p t i b z) := by
  intro u v h
  apply congrArg (person t b i)
  funext d
  by_cases h0 : d ∈ ports p i
  · simp [patch,h0,h d h0]
  simp [patch,h0]

lemma track_good (hz : 0 < mass p z) {y : Roll} (hy : 0 < mass p y)
    (t : Tab) (i : Player) (b : Bool) :
    track p t i b z y=person t b i y := by
  unfold track person output
  congr 2
  funext d
  by_cases he : d.val ∈ live p
  · rw [patch,if_pos (show d.val∈ports p i from Finset.mem_filter.mpr ⟨he,d.property⟩)]
  have hh : z d.val=y d.val := by
    by_contra h
    exact he (difference hz hy h)
  simp [patch,hh]

lemma IsolatedFrom.none (hi : IsolatedFrom p i S) (d : Axis) (hd : d ∈ ports p i) :
    Disjoint d.val S := by
  apply Finset.disjoint_left.mpr
  intro j hj hS
  have he : i≠j := fun e => hi.1 (e ▸ hS)
  obtain ⟨hl,hk⟩ := Finset.mem_filter.mp hd
  exact hi.2 _ hS ⟨he,(spoke_only he hk hj) ▸ hl⟩

lemma projected (ht : Least p t (value 7) w) (hz : 0 < mass p z)
    (hi : IsolatedFrom p i S) (hj : IsolatedFrom p j S) (hne : i≠j) (hl : ¬Link p i j)
    (b : Bool) :
    value 7 ≤ avg p (track p t i b z)*avg p (track p t j b z)*avg p (raw t b S) := by
  let L := ports p i ∪ ports p j
  have h1 : Disjoint (ports p i) (ports p j) := by
    apply Finset.disjoint_left.mpr
    intro d hd he
    obtain ⟨h0,hx⟩ := Finset.mem_filter.mp hd
    exact hl ⟨hne,(spoke_only hne hx (Finset.mem_filter.mp he).2) ▸ h0⟩
  have hu : Uses Lᶜ (raw t b S) := by
    intro x y he
    apply raw_sees
    intro k hk d hkd
    apply he
    apply Finset.mem_compl.mpr
    intro hp
    rcases Finset.mem_union.mp hp with h|h
    · exact Finset.disjoint_left.mp (hi.none d h) hkd hk
    exact Finset.disjoint_left.mp (hj.none d h) hkd hk
  have hx := track_uses p t i b z
  have hy := track_uses p t j b z
  have h0 : winMass t b p=value 7 := by cases b;exact ht.balancedT;exact ht.balancedH
  rw [←h0,←hx.indep hy h1,←(hx.union hy).indep hu
    (Finset.disjoint_left.mpr fun _ h hh => (Finset.mem_compl.mp hh) h)]
  apply avg_support_le
  intro y h
  rw [track_good hz h,track_good hz h]
  rcases le_or_gt (win t b y) 0 with hh|hh
  · exact hh.trans (mul_nonneg (mul_nonneg (face_range _ _).1 (face_range _ _).1)
      (raw_nn _ _ _ _))
  have hwin : Wins t p b y := ⟨h,hh⟩
  rw [hwin.person_one ht.admissible,hwin.person_one ht.admissible,one_mul,one_mul]
  exact win_le_raw t b S y

theorem cut_three (ht : Least p t (value 7) w) (hS : S.card=3)
    (hi : IsolatedFrom p i S) (hj : IsolatedFrom p j S) (hne : i≠j) (hl : ¬Link p i j)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x) :
    value 7 ≤ headScore 2 x (pairBias x) := by
  obtain ⟨z,hz⟩ := ht.winning true
  have hU (k : Player) : avg p (track p t k true z) ∈ Set.Icc (0:ℝ) 1 :=
    Soft.avg_unit p (fun y => face_range true (output t k (patch (ports p k) z y)))
  have h1 := projected ht hz.1 hi hj hne hl true
  have h2 := projected ht hz.1 hi hj hne hl false
  have hv (k : Player) : avg p (track p t k false z)=1-avg p (track p t k true z) :=
    avg_compl p (track p t k true z)
  rw [hv,hv] at h2
  exact projected_pair ht.admissible hS (hU i) (hU j) h1 h2 hx he

end Wire

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
