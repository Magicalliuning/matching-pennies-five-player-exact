import TriScalar

/-! A local response on two triangle signals, written in the order
of a cycle. A true bit always denotes the preferred colour. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
abbrev Rule := Bool → Bool → Bool
def flag (b : Bool) : ℝ := if b then 1 else 0
def both : Rule := fun x y => x && y
def bern (a : ℝ) (f : Bool → ℝ) := (1-a)*f false + a*f true
def law3 (a b c : ℝ) (f : Bool → Bool → Bool → ℝ) :=
  bern a fun x => bern b fun y => bern c fun z => f x y z
def colour (s x : Bool) : ℝ := if s then flag x else 1-flag x
def event3 (F G H : Rule) (s : Bool) (x y z : Bool) :=
  colour s (F x y) * colour s (G y z) * colour s (H z x)
def mass3 (a b c : ℝ) (F G H : Rule) (s : Bool) :=
  law3 a b c (event3 F G H s)
def loss (F : Rule) : ℝ := if F = both then 0 else 1
def penalty (u v w : ℝ) :=
  1 - 7/200*(u+v+w) + 57/100*(u*v+v*w+w*u) + 114/100*(u*v*w)

variable {a b c : ℝ} {F G H : Rule}

lemma flag_range (b : Bool) : flag b ∈ Set.Icc (0:ℝ) 1 := by cases b <;> norm_num [flag]

lemma bern_mono (ha : Band a) {f g : Bool → ℝ} (h : ∀ x, f x ≤ g x) :
    bern a f ≤ bern a g :=
  add_le_add (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr ha.open01.2.le))
    (mul_le_mul_of_nonneg_left (h _) ha.open01.1.le)

lemma bern_const (a x : ℝ) : bern a (fun _ => x) = x := by unfold bern;ring_nf

lemma bern_range (ha : Band a) {f : Bool → ℝ} (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    bern a f ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact (bern_const a 0).ge.trans (bern_mono ha fun x => (h x).1)
  · exact (bern_mono ha fun x => (h x).2).trans_eq (bern_const a 1)

lemma law3_mono (ha : Band a) (hb : Band b) (hc : Band c)
    {f g : Bool → Bool → Bool → ℝ} (h : ∀ x y z, f x y z ≤ g x y z) :
    law3 a b c f ≤ law3 a b c g :=
  bern_mono ha fun x => bern_mono hb fun y => bern_mono hc fun z => h x y z

lemma law3_const (a b c r : ℝ) : law3 a b c (fun _ _ _ => r) = r := by
  simp only [law3,bern_const]

lemma law3_rotate (a b c : ℝ) (f : Bool → Bool → Bool → ℝ) :
    law3 a b c f = law3 b c a (fun y z x => f x y z) := by
  unfold law3 bern
  ring_nf

lemma mass3_rotate (a b c : ℝ) (F G H : Rule) (s : Bool) :
    mass3 a b c F G H s = mass3 b c a G H F s := by
  unfold mass3
  rw [law3_rotate]
  congr 1
  funext y z x
  unfold event3
  ring_nf

lemma mass3_nn (ha : Band a) (hb : Band b) (hc : Band c)
    (F G H : Rule) (s : Bool) : 0 ≤ mass3 a b c F G H s := by
  refine (law3_const a b c 0).ge.trans (law3_mono ha hb hc ?_)
  intro x y z
  have hn (u : Bool) : 0 ≤ colour s u := by cases s <;> cases u <;> norm_num [colour,flag]
  exact mul_nonneg (mul_nonneg (hn _) (hn _)) (hn _)

lemma mass3_sum (ha : Band a) (hb : Band b) (hc : Band c) (F G H : Rule) :
    mass3 a b c F G H true + mass3 a b c F G H false ≤ 1 := by
  have hpt (x y z : Bool) : event3 F G H true x y z + event3 F G H false x y z ≤ 1 := by
    unfold event3
    cases F x y <;> cases G y z <;> cases H z x <;> norm_num [colour,flag]
  have he := law3_mono ha hb hc (f:=fun x y z =>
    event3 F G H true x y z + event3 F G H false x y z) (g:=fun _ _ _ => 1) hpt
  rw [law3_const] at he
  apply le_trans _ he
  unfold mass3 law3 bern
  exact le_of_eq (by ring_nf)

lemma twoH (a b c : ℝ) (H : Rule) :
    mass3 a b c both both H true = a*b*c*flag (H true true) := by
  simp [mass3,law3,bern,event3,colour,both,flag]
  ring_nf

lemma twoT (a b c : ℝ) (H : Rule) :
    mass3 a b c both both H false = onlyTwo b a c -
      ((1-a)*(1-c)*flag (H false false) + a*(1-b)*(1-c)*flag (H false true) +
       (1-a)*(1-b)*c*flag (H true false) + a*(1-b)*c*flag (H true true)) := by
  simp only [mass3,law3,bern,event3,colour,both,flag,onlyTwo,Bool.and_false,
    Bool.and_true,Bool.false_eq_true,↓reduceIte]
  ring_nf

lemma cleanHT (a b c : ℝ) :
    mass3 a b c both both both true = a*b*c ∧
      mass3 a b c both both both false = tailTri a b c := by
  rw [twoH,twoT]
  simp [flag,both,onlyTwo,tailTri]
  ring_nf

lemma singleHT (ha : Band a) (hb : Band b) (hc : Band c) (hne : H ≠ both) :
    mass3 a b c both both H true = 0 ∧
      mass3 a b c both both H false ≤ 442944/1000000 ∨
    mass3 a b c both both H true ≤ (13/20:ℝ)^3 ∧
      mass3 a b c both both H false ≤ 295488/1000000 - (7/20:ℝ)^3 := by
  rw [twoH,twoT]
  have ha0 := ha.open01.1
  have hb0 := hb.open01.1
  have hc0 := hc.open01.1
  have ha' : 7/20 ≤ 1-a := by linarith [ha.2]
  have hb' : 7/20 ≤ 1-b := by linarith [hb.2]
  have hc' : 7/20 ≤ 1-c := by linarith [hc.2]
  have ha1 := sub_pos.mpr ha.open01.2
  have hb1 := sub_pos.mpr hb.open01.2
  have hc1 := sub_pos.mpr hc.open01.2
  have hu := hb.two ha hc
  have hv := ha.symm_bound hb hc
  have hw := (ha.geom hb hc).tri.2
  have hT : onlyTwo b a c - a*(1-b)*c ≤ 295488/1000000 := by
    rw [show onlyTwo b a c - a*(1-b)*c = tailTri a b c by unfold onlyTwo tailTri;ring]
    exact hv.trans hw
  have h00 := mul_nonneg (show 0 ≤ (1-a)*(1-c) by positivity) (flag_range (H false false)).1
  have h01 := mul_nonneg (show 0 ≤ a*(1-b)*(1-c) by positivity) (flag_range (H false true)).1
  have h10 := mul_nonneg (show 0 ≤ (1-a)*(1-b)*c by positivity) (flag_range (H true false)).1
  cases he : H true true
  · left
    simp only [show flag false = 0 by rfl,mul_zero,true_and]
    linarith only [hu,h00,h01,h10]
  · right
    simp only [show flag true = 1 by rfl,mul_one]
    constructor
    · rw [show (13/20:ℝ)^3 = 13/20*(13/20)*(13/20) by ring]
      exact mul_le_mul (mul_le_mul ha.2 hb.2 hb0.le (by norm_num)) hc.2 hc0.le (by norm_num)
    by_cases h0 : H false false = true
    · rw [h0,show flag true=1 by rfl,mul_one]
      linarith only [hT,h01,h10,mul_le_mul ha' hc' (by norm_num) ha1.le]
    by_cases h1 : H false true = true
    · rw [h1,show flag true=1 by rfl,mul_one]
      have hx := mul_le_mul (mul_le_mul ha.1 hb' (by norm_num) ha0.le) hc'
        (by norm_num) (mul_pos ha0 hb1).le
      linarith only [hT,h00,h10,hx]
    have h2 : H true false = true := by
      by_contra hn
      apply hne
      funext x y
      cases x <;> cases y <;> simp [both,Bool.eq_false_iff.mpr h0,Bool.eq_false_iff.mpr h1,
        Bool.eq_false_iff.mpr hn,he]
    rw [h2,show flag true=1 by rfl,mul_one]
    have hx := mul_le_mul (mul_le_mul ha' hb' (by norm_num) ha1.le) hc.1
      (by norm_num) (mul_pos ha1 hb1).le
    linarith only [hT,h00,h01,hx]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
