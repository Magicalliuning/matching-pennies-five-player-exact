import FourMoment
/-! First-moment bound for the three members of any block of seven.
This file treats a fixed pure internal table. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Small
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {a b c x : ℝ} {F G H : Rule}

def red (a b c : ℝ) (F G H : Rule) := 8*(mass3 a b c F G H true * mass3 a b c F G H false)
def either : Rule := fun u v => u || v
def IsTwo (F : Rule) := F=both ∨ F=either

lemma rot (a b c : ℝ) (F G H : Rule) : red a b c F G H = red b c a G H F := by
  unfold red
  rw [mass3_rotate a b c F G H true,mass3_rotate a b c F G H false]

lemma product_poly (hx : x ∈ Set.Icc (0:ℝ) 1) :
    8*(x^3*triB x) ≤ 6197/10000 := by
  rcases hx.2.eq_or_lt with h|h
  · rw [h];norm_num [triB]
  rw [←sub_nonneg]
  rcases lt_or_ge x (16/25) with h1|h1
  · obtain ⟨u,hu,he⟩ := Wedge.rescale hx.1 h1
    rw [he];unfold triB;field_simp;ring_nf;positivity
  rcases lt_or_ge x (13/20) with h2|h2
  · obtain ⟨u,hu,he⟩ := Wedge.rescale h1 h2
    rw [he];unfold triB;field_simp;ring_nf;positivity
  · obtain ⟨u,hu,he⟩ := Wedge.rescale h2 h
    rw [he];unfold triB;field_simp;ring_nf;positivity

lemma and_product (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) : red a b c both both both ≤ 6197/10000 := by
  have h := full_geom ha hb hc
  have he := product_poly h.1
  have h0 := mul_nonneg (mul_nonneg ha.1 hb.1) hc.1
  rw [cr_cube h0] at he
  rw [red,(cleanHT _ _ _).1,(cleanHT _ _ _).2]
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.2 h0) (by norm_num)) he

lemma or_product (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) : red a b c either either either ≤ 6197/10000 := by
  have h {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
      1-x ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  have he (s : Bool) :
      mass3 a b c either either either s = mass3 (1-a) (1-b) (1-c) both both both (!s) := by
    cases s <;> simp [mass3,law3,bern,event3,colour,flag,either,both]
    all_goals ring
  rw [red,he,he,mul_comm (mass3 _ _ _ _ _ _ _)]
  exact and_product (h ha) (h hb) (h hc)

lemma bern_order (ha : a ∈ Set.Icc (0:ℝ) 1) {f g : Bool → ℝ} (h : ∀ u, f u ≤ g u) :
    bern a f ≤ bern a g :=
  add_le_add (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr ha.2))
    (mul_le_mul_of_nonneg_left (h _) ha.1)

lemma law_order (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) {u v : Bool → Bool → Bool → ℝ}
    (h : ∀ i j k, u i j k ≤ v i j k) : law3 a b c u ≤ law3 a b c v :=
  bern_order ha fun i => bern_order hb fun j => bern_order hc fun k => h i j k

lemma colour_i (s x : Bool) : colour s x ∈ Set.Icc (0:ℝ) 1 := by
  cases s <;> cases x <;> norm_num [colour,flag]

lemma red_independent (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (J : Bool → Bool)
    (hd : ∀ s i j k, event3 F G H s i j k ≤ colour s (J j)*colour s (H k i)) :
    red a b c F G H ≤ 6197/10000 := by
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

lemma classify (h : ordered F) : IsTwo F ∨
    (∃ J : Bool → Bool, ∀ i j, F i j=J j) ∨ (∃ J : Bool → Bool, ∀ i j, F i j=J i) := by
  cases he : F false false
  · cases he' : F true true
    · right;left;refine ⟨fun _ => false,fun i j => ?_⟩
      exact le_antisymm ((h i j true true (Bool.le_true _) (Bool.le_true _)).trans_eq he')
        (Bool.false_le _)
    cases hi : F false true <;> cases hj : F true false
    · left;left;funext i j;cases i <;> cases j <;> simp [both,he,he',hi,hj]
    · right;right;refine ⟨id,?_⟩; intro i j;cases i <;> cases j <;> simp [he,he',hi,hj]
    · right;left;refine ⟨id,?_⟩;intro i j;cases i <;> cases j <;> simp [he,he',hi,hj]
    · left;right;funext i j;cases i <;> cases j <;> simp [either,he,he',hi,hj]
  · right;left;refine ⟨fun _ => true,fun i j => ?_⟩
    exact le_antisymm (Bool.le_true _)
      (he ▸ h false false i j (Bool.false_le _) (Bool.false_le _))

lemma must_agree (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hF : ordered F) (hG : ordered G)
    (h : 6197/10000 < red a b c F G H) : IsTwo F ∧ F=G := by
  have hor : ∀ J : Bool → Bool, ¬ (∀ s i j k, event3 F G H s i j k ≤ colour s (J j)*colour s (H k i)) :=
    fun J hh => h.not_ge (red_independent ha hb hc J hh)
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
      apply red_independent hc ha hb J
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
      apply red_independent hb hc ha J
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

theorem pure (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hF : ordered F) (hG : ordered G) (hH : ordered H) :
    red a b c F G H ≤ 6197/10000 := by
  by_contra! hh
  have h1 := must_agree ha hb hc hF hG hh
  have h2 := must_agree hb hc ha hG hH (lt_of_lt_of_eq hh (rot a b c F G H))
  rw [←h2.2,←h1.2] at hh
  rcases h1.1 with rfl|rfl
  · exact hh.not_ge (and_product ha hb hc)
  · exact hh.not_ge (or_product ha hb hc)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Small
