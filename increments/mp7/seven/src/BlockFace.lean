import SoloExclude
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Small
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {a b c x : ℝ} {F G H : Rule}

lemma one_input (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (J : Bool → Bool)
    (hd : ∀ s i j k, event3 F G H s i j k ≤ colour s (J j)*colour s (H k i)) :
    red a b c F G H ≤ 1/2 := by
  let X (s : Bool) := bern b (fun j => colour s (J j))
  let Y (s : Bool) := bern a fun i => bern c fun k => colour s (H k i)
  have he (s : Bool) : mass3 a b c F G H s ≤ X s*Y s := by
    apply le_trans (law_order ha hb hc (hd s))
    apply le_of_eq
    unfold law3 X Y bern
    ring
  have hn (s : Bool) : 0 ≤ mass3 a b c F G H s := by
    apply le_trans (law3_const a b c 0).ge
    exact law_order ha hb hc fun i j k =>
      mul_nonneg (mul_nonneg (colour_i _ _).1 (colour_i _ _).1) (colour_i _ _).1
  have h0 (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (f : Bool → ℝ) (hf : ∀ j, 0 ≤ f j) :
      0 ≤ bern p f := (bern_const p 0).ge.trans (bern_order hp hf)
  have hy (s : Bool) : 0 ≤ Y s := h0 a ha _ fun i => h0 c hc _ fun k => (colour_i _ _).1
  have hu : X true + X false=1 := by simp [X,bern,colour];ring
  have hv : Y true + Y false=1 := by simp [Y,bern,colour];ring
  have cap {x y : ℝ} (h : x+y=1) : x*y ≤ 1/4 := by
    linarith only [sq_nonneg (x-y),congrArg (fun u => u^2) h]
  have hx := mul_le_mul (he true) (he false) (hn false) ((hn true).trans (he true))
  have hz := mul_le_mul (cap hu) (cap hv) (mul_nonneg (hy _) (hy _)) (by norm_num)
  unfold red
  linarith only [hx,hz]

lemma same_two (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hF : ordered F) (hG : ordered G)
    (h : 1/2 < red a b c F G H) : IsTwo F ∧ F=G := by
  have hor : ∀ J : Bool → Bool, ¬ (∀ s i j k, event3 F G H s i j k ≤ colour s (J j)*colour s (H k i)) :=
    fun J hh => h.not_ge (one_input ha hb hc J hh)
  have sF : IsTwo F := by
    rcases classify hF with hh|⟨J,hj⟩|⟨J,hj⟩
    · exact hh
    · apply False.elim
      apply hor J
      intro s i j k
      rw [event3,hj]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (colour_i _ _).1
        (colour_i _ _).2) (colour_i _ _).1
    · rw [rot,rot] at h
      apply False.elim
      apply h.not_ge
      apply one_input hc ha hb J
      intro s i j k
      rw [event3,hj]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (colour_i _ _).1
        (colour_i _ _).2) (colour_i _ _).1
  have sG : IsTwo G := by
    rcases classify hG with hh|⟨J,hj⟩|⟨J,hj⟩
    · exact hh
    · rw [rot] at h
      apply False.elim
      apply h.not_ge
      apply one_input hb hc ha J
      intro s i j k
      rw [event3,hj]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (colour_i _ _).1
        (colour_i _ _).2) (colour_i _ _).1
    · apply False.elim
      apply hor J
      intro s i j k
      rw [event3,hj]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (colour_i _ _).1
        (colour_i _ _).2) (colour_i _ _).1
  refine ⟨sF,?_⟩
  rcases sF with rfl|rfl <;> rcases sG with rfl|rfl
  · rfl
  · apply False.elim;apply hor id
    intro s i j k
    cases h0 : H k i <;> simp only [event3,h0] <;> cases s <;> cases i <;> cases j <;> cases k <;>
      norm_num [both,either,colour,flag]
  · apply False.elim;apply hor id
    intro s i j k
    cases h0 : H k i <;> simp only [event3,h0] <;> cases s <;> cases i <;> cases j <;> cases k <;>
      norm_num [both,either,colour,flag]
  · rfl

def Faces (x y : ℝ) : Prop :=
  ∃ u ∈ Set.Icc (0:ℝ) 1, (x≤u^3 ∧ y≤triB u) ∨ (y≤u^3 ∧ x≤triB u)

lemma Faces.lower {x y s t : ℝ} (h : Faces x y) (hs : s≤x) (ht : t≤y) :
    Faces s t := by
  obtain ⟨u,hu,h1|h1⟩ := h
  · exact ⟨u,hu,.inl ⟨hs.trans h1.1,ht.trans h1.2⟩⟩
  exact ⟨u,hu,.inr ⟨ht.trans h1.1,hs.trans h1.2⟩⟩

lemma pure_face (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hF : ordered F) (hG : ordered G) (hH : ordered H)
    (h : 1/2 < red a b c F G H) :
    Faces (mass3 a b c F G H true) (mass3 a b c F G H false) := by
  have h1 := same_two ha hb hc hF hG h
  have h2 := same_two hb hc ha hG hH (lt_of_lt_of_eq h (rot a b c F G H))
  rw [←h2.2,←h1.2]
  rcases h1.1 with rfl|rfl
  · obtain ⟨hu,hv⟩ := full_geom ha hb hc
    rw [(cleanHT _ _ _).1,(cleanHT _ _ _).2]
    exact ⟨_,hu,.inl ⟨(cr_cube (mul_nonneg (mul_nonneg ha.1 hb.1) hc.1)).ge,hv⟩⟩
  have hi {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
      1-x ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  have he (s : Bool) :
      mass3 a b c either either either s = mass3 (1-a) (1-b) (1-c) both both both (!s) := by
    cases s <;> simp [mass3,law3,bern,event3,colour,flag,either,both]
    all_goals ring
  rw [he,he,Bool.not_true,Bool.not_false,(cleanHT _ _ _).1,(cleanHT _ _ _).2]
  obtain ⟨hu,hv⟩ := full_geom (hi ha) (hi hb) (hi hc)
  exact ⟨_,hu,.inr ⟨(cr_cube (mul_nonneg (mul_nonneg (hi ha).1 (hi hb).1) (hi hc).1)).ge,hv⟩⟩

theorem mixed_face (a b c : I) (F G H : Entry)
    (h : 1/2<8*(column a b c F G H true * column a b c F G H false)) :
    Faces (column a b c F G H true) (column a b c F G H false) := by
  let p := assign a b c
  let t := make F G H
  obtain ⟨q,u,hu,h1,h2⟩ := Pareto.dominate (by decide : 2 ≤ 3)
    (bprofile p t) (bprofile_meas _ _)
  rw [head_eq] at h1
  rw [tail_eq] at h2
  rw [←made _ _ _ _ _ _ true,←made _ _ _ _ _ _ false] at h ⊢
  have hx (s : Bool) : 0 ≤ avg p (evaluate t s) :=
    avg_nonneg (fun _ => Finset.prod_nonneg fun _ _ => (face_range _ _).1) _
  have hn := h.trans_le (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (hx false)
    ((hx true).trans h1)) (by norm_num : (0:ℝ)≤8))
  apply Faces.lower _ h1 h2
  change 1/2<8*(avg q (evaluate u true)*avg q (evaluate u false)) at hn
  change Faces (avg q (evaluate u true)) (avg q (evaluate u false))
  rw [det_law hu,det_law hu] at hn ⊢
  obtain ⟨h0,h1,h2⟩ := ord_rows hu
  exact pure_face (q D).property (q E).property (q J).property h0 h1 h2 hn

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Small
