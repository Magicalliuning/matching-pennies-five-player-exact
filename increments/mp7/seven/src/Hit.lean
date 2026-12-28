import Gate

/-! Necessary signals of the two global success events. The events
are only examined on the support, including at degenerate biases. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t u : Tab} {w : ℝ} {b : Bool} {d e : Axis} {i : Player} {x y : Roll}

def Wins (t : Tab) (p : Bias) (b : Bool) (z : Roll) :=
  0 < mass p z ∧ 0 < win t b z
def Forces (t : Tab) (p : Bias) (d : Axis) (b : Bool) :=
  ∀ z, Wins t p b z → z d = b
def Decodes (t : Tab) (p : Bias) (d : Axis) := ∀ b, Forces t p d b

lemma Least.winning (h : Least p t (value 7) w) (b : Bool) :
    ∃ z, Wins t p b z := by
  have hv : 0 < value 7 := lt_trans (by norm_num [Vlo]) lower_numeric
  have he : winMass t b p = value 7 := by cases b;exact h.balancedT;exact h.balancedH
  exact avg_pos (hv.trans_eq he.symm)

theorem Wins.hit (hx : Wins t p true x) (hy : Wins t p false y)
    (ht : Admissible t) (i : Player) :
    ∃ d ∈ live p, i ∈ d.val ∧ x d = true ∧ y d = false := by
  by_contra! hn
  have hle : output t i x ≤ output t i y := by
    apply ht.1 i
    intro j
    change x j.val ≤ y j.val
    by_cases he : x j.val = y j.val
    · exact he.le
    have hd := difference hx.1 hy.1 he
    have hh := hn _ hd j.property
    cases a : x j.val <;> cases c : y j.val <;> simp [a,c] at hh ⊢
  have hu := win_support ht hx.2 i
  have hv := win_support ht hy.2 i
  rw [hu,hv] at hle
  exact not_le.mpr (show (0:I)<1 from zero_lt_one) hle

lemma Least.incident (h : Least p t (value 7) w) (i : Player) :
    ∃ d ∈ live p, i ∈ d.val := by
  obtain ⟨x,hx⟩ := h.winning true
  obtain ⟨y,hy⟩ := h.winning false
  obtain ⟨d,hd,hi,_⟩ := hx.hit hy h.admissible i
  exact ⟨d,hd,hi⟩

lemma Least.leaf (h : Least p t (value 7) w)
    (hi : ∀ e ∈ live p, i ∈ e.val → e=d) : Decodes t p d := by
  have he (x y : Roll) (hx : Wins t p true x) (hy : Wins t p false y) :
      x d=true ∧ y d=false := by
    obtain ⟨e,he,hi',hx',hy'⟩ := hx.hit hy h.admissible i
    rw [hi e he hi'] at hx' hy'
    exact ⟨hx',hy'⟩
  intro b z hz
  cases b
  · obtain ⟨x,hx⟩ := h.winning true
    exact (he _ _ hx hz).2
  · obtain ⟨y,hy⟩ := h.winning false
    exact (he _ _ hz hy).1

lemma Decodes.live_axis (h : Decodes t p d) (hl : Least p t (value 7) w) : d ∈ live p := by
  obtain ⟨x,hx⟩ := hl.winning true
  obtain ⟨y,hy⟩ := hl.winning false
  exact difference hx.1 hy.1 (by rw [h true _ hx,h false _ hy];decide)

lemma Least.retain (h : Least p t (value 7) w) (hu : Admissible u)
    (he : ∀ b z, Wins t p b z → win u b z = 1) : ∃ v, Least p u (value 7) v := by
  obtain ⟨d,hd,_⟩ := h.incident 0
  have h1 (b : Bool) : value 7 ≤ winMass u b p := by
    have hx : winMass t b p = value 7 := by cases b;exact h.balancedT;exact h.balancedH
    rw [←hx]
    apply avg_support_le
    intro z hz
    rcases le_or_gt (win t b z) 0 with h0|h0
    · exact h0.trans (Finset.prod_nonneg fun _ _ => (face_range _ _).1)
    rw [he _ z ⟨hz,h0⟩]
    exact Finset.prod_le_one (fun _ _ => (face_range _ _).1) (fun _ _ => (face_range _ _).2)
  obtain ⟨hh,ht,v,hv,ha⟩ := active_weight p (plus u) (minus u) (value 7)
    (fun q => (value_attained 7).2 ⟨(q,u),rfl⟩) (le_min (h1 true) (h1 false)) ⟨d,hd⟩
    (fun _ hq b => h.minimal _ (pin_live hq b) _ hu)
  exact ⟨v,hu,hh,ht,hv,ha,h.minimal⟩

def copyAt (t : Tab) (d : Axis) : Tab :=
  fun j z => if hj : j ∈ d.val then if z ⟨d,hj⟩ then 1 else 0 else t j z

lemma copyAt_adm (ht : Admissible t) (d : Axis) : Admissible (copyAt t d) := by
  constructor
  · intro i x y hxy
    by_cases hi : i ∈ d.val
    · have hu := hxy ⟨d,hi⟩
      unfold copyAt
      rw [dif_pos hi,dif_pos hi]
      cases hx : x ⟨d,hi⟩ <;> cases hy : y ⟨d,hi⟩ <;> simp [hx,hy] at hu ⊢
      exact (by decide : ¬ true ≤ false) hu
    · simpa only [copyAt,dif_neg hi] using ht.1 i hxy
  · intro i z
    by_cases hi : i ∈ d.val
    · cases hx : z ⟨d,hi⟩ <;> simp [copyAt,hi,hx]
    · simpa only [copyAt,dif_neg hi] using ht.2 i z

lemma copyAt_in (t : Tab) (hi : i ∈ d.val) (z : Roll) :
    output (copyAt t d) i z = if z d then 1 else 0 := by
  simp [output,copyAt,hi]

lemma Decodes.copy_optimal (h : Decodes t p d) (hl : Least p t (value 7) w) :
    ∃ v, Least p (copyAt t d) (value 7) v := by
  apply hl.retain (copyAt_adm hl.admissible _)
  intro b z hz
  apply Finset.prod_eq_one
  intro j _
  by_cases hj : j ∈ d.val
  · rw [copyAt_in _ hj,h b z hz]
    cases b <;> simp [face]
  · have he : output (copyAt t d) j z = output t j z := by simp [output,copyAt,hj]
    rw [he,win_support hl.admissible hz.2 j]
    cases b <;> simp [face]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
