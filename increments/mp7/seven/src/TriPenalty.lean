import TriLaw

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {a b c x : ℝ} {F G H : Rule}

def openBoth (G H : Rule) (z : Bool) := flag (G true z && H z true)

lemma oneH (a b c : ℝ) (G H : Rule) :
    mass3 a b c both G H true = a*b*bern c (openBoth G H) := by
  have he (x y z : Bool) : event3 both G H true x y z = flag x * flag y * openBoth G H z := by
    cases x <;> cases y <;> cases h : G true z <;> cases h' : H z true <;>
      simp [event3,colour,both,flag,openBoth,h,h']
  unfold mass3
  rw [show event3 both G H true =
    fun x y z => flag x * flag y * openBoth G H z from funext fun x => funext fun y =>
      funext (he x y)]
  unfold law3 bern
  simp only [show flag false=0 by rfl,show flag true=1 by rfl]
  ring

lemma oneT (ha : Band a) (hb : Band b) (hc : Band c) (G H : Rule) :
    mass3 a b c both G H false ≤
      (1-bern c (openBoth G H))*(1-a*b)+bern c (openBoth G H)*(1-a)*(1-b) := by
  let f (x y z : Bool) := (1-openBoth G H z)*(1-flag x*flag y) +
      openBoth G H z*(1-flag x)*(1-flag y)
  have h (x y z : Bool) : event3 both G H false x y z ≤ f x y z := by
    cases x <;> cases y <;>
      cases hu : G true z <;> cases hv : H z true <;>
      cases hs : G false z <;> cases ht : H z false <;>
      norm_num [f,event3,both,flag,openBoth,colour,hu,hv,hs,ht]
  apply le_trans (law3_mono ha hb hc h)
  unfold f law3 bern
  simp only [show flag false=0 by rfl,show flag true=1 by rfl]
  exact le_of_eq (by ring)

lemma one_bound (ha : Band a) (hb : Band b) (hc : Band c) (hx : Band x) (G H : Rule) :
    energy x (mass3 a b c both G H true) (mass3 a b c both G H false) ≤ 3/2 := by
  have hu := bern_range hc (f:=openBoth G H) (fun _ => flag_range _)
  refine energy_double hx (mass3_nn ha hb hc _ _ _ _) (mass3_nn ha hb hc _ _ _ _) hu ?_ ?_
  · rw [oneH,sq (13/20:ℝ)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul ha.2 hb.2 hb.open01.1.le (by norm_num)) hu.1
  · refine (oneT ha hb hc G H).trans ?_
    rw [mul_assoc (bern _ _)]
    refine add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _)
      (sub_nonneg.mpr hu.2)) (mul_le_mul_of_nonneg_left ?_ hu.1)
    · rw [sq]
      exact mul_le_mul ha.1 hb.1 (by norm_num) ha.open01.1.le
    · rw [sq]
      exact mul_le_mul (sub_le_sub_left ha.1 _) (sub_le_sub_left hb.1 _)
        (sub_nonneg.mpr hb.open01.2.le) (by norm_num)

def pays (a b c x : ℝ) (F G H : Rule) : Prop :=
  energy x (mass3 a b c F G H true) (mass3 a b c F G H false) ≤
    penalty (loss F) (loss G) (loss H)

lemma pays.rot (h : pays b c a x G H F) : pays a b c x F G H := by
  unfold pays
  rw [mass3_rotate a b c F G H true,mass3_rotate a b c F G H false,
    show penalty (loss F) (loss G) (loss H) = penalty (loss G) (loss H) (loss F) by
      unfold penalty;ring]
  exact h

lemma pays_two (ha : Band a) (hb : Band b) (hc : Band c) (hx : Band x)
    (hH : H ≠ both) : pays a b c x both both H := by
  unfold pays
  refine (energy_single hx (mass3_nn ha hb hc _ _ _ _) (mass3_nn ha hb hc _ _ _ _)
    (singleHT ha hb hc hH)).trans ?_
  norm_num [penalty,loss,hH]

lemma pays_one (ha : Band a) (hb : Band b) (hc : Band c) (hx : Band x)
    (hG : G ≠ both) (hH : H ≠ both) : pays a b c x both G H := by
  unfold pays
  refine (one_bound ha hb hc hx G H).trans ?_
  norm_num [penalty,loss,hG,hH]

theorem pays_all (ha : Band a) (hb : Band b) (hc : Band c) (F G H : Rule) :
    pays a b c (cr (a*b*c)) F G H := by
  have hx := ha.geom hb hc
  by_cases hF : F = both
  · subst F
    by_cases hG : G = both
    · subst G
      by_cases hH : H = both
      · subst H
        unfold pays
        have h0 := ha.open01.1
        have h1 := hb.open01.1
        have h2 := hc.open01.1
        refine (energy_clean hx (mass3_nn ha hb hc _ _ _ _) (mass3_nn ha hb hc _ _ _ _)
          ?_ ?_).trans ?_
        · rw [(cleanHT a b c).1,cr_cube (by positivity)]
        · rw [(cleanHT a b c).2]
          exact ha.symm_bound hb hc
        · norm_num [penalty,loss]
      · exact pays_two ha hb hc hx hH
    · by_cases hH : H = both
      · subst H; exact (pays_two hc ha hb hx hG).rot.rot
      · exact pays_one ha hb hc hx hG hH
  · by_cases hG : G = both
    · subst G
      by_cases hH : H = both
      · subst H; exact (pays_two hb hc ha hx hF).rot
      · exact (pays_one hb hc ha hx hH hF).rot
    · by_cases hH : H = both
      · subst H; exact (pays_one hc ha hb hx hF hG).rot.rot
      unfold pays
      refine (energy_all hx (mass3_nn ha hb hc _ _ _ _) (mass3_nn ha hb hc _ _ _ _)
        (mass3_sum ha hb hc F G H)).trans ?_
      norm_num [penalty,loss,hF,hG,hH]

lemma small_penalty (ha : a ∈ Set.Icc (0:ℝ) (1/20)) (hb : b ∈ Set.Icc (0:ℝ) (1/20))
    (hc : c ∈ Set.Icc (0:ℝ) (1/20)) : penalty a b c ≤ 1 := by
  unfold penalty
  have h0 := mul_le_mul_of_nonneg_left hb.2 ha.1
  have h1 := mul_le_mul_of_nonneg_left hc.2 hb.1
  have h2 := mul_le_mul_of_nonneg_left ha.2 hc.1
  have h3 := mul_le_mul_of_nonneg_left hc.2 (mul_nonneg ha.1 hb.1)
  linarith only [h0,h1,h2,h3,ha.1,hb.1,hc.1]

lemma avg_penalty {U V W : Kernel} {S T R : Finset Axis} (p : Bias)
    (hU : Uses S U) (hV : Uses T V) (hW : Uses R W)
    (h1 : Disjoint S T) (h2 : Disjoint T R) (h3 : Disjoint R S) :
    avg p (fun z => penalty (U z) (V z) (W z)) = penalty (avg p U) (avg p V) (avg p W) := by
  have hd : Disjoint (S ∪ T) R := Finset.disjoint_union_left.mpr ⟨h3.symm,h2⟩
  have hu := (hU.union hV).indep hW hd p
  unfold penalty
  simp only [avg_add,avg_sub,avg_left,avg_one,hu,hU.indep hV h1 p,hV.indep hW h2 p,
    hW.indep hU h3 p]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
