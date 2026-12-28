import PairTrade
/-! Changing two signals seen by disjoint pairs. Both arms may
be fixed while the original values of all other signals are kept. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

structure Arms where
  d : Axis
  e : Axis
  f : Axis
  g : Axis
  de : d ≠ e
  ef : e ≠ f
  df : Disjoint d.val f.val
  ext : ∀ i ∉ e.val, i ∉ g.val → i ∉ d.val ∧ i ∉ f.val

variable {p : Bias} {t : Tab} {b : Bool} {i : Player} {x y : Roll}

def Towards (b : Bool) (x y : Roll) := ∀ d, x d=b → y d=b
lemma Towards.on_row (h : Towards b x y) (ht : Admissible t) (i : Player) :
    person t b i x ≤ person t b i y := by
  cases b
  · apply sub_le_sub_left
    apply mono_output ht
    intro d
    cases hx : x d
    · rw [h d hx]
    · exact Bool.le_true _
  · apply mono_output ht
    intro d
    cases hx : x d
    · exact Bool.false_le _
    · rw [h d hx]

lemma Towards.on_team (h : Towards b x y) (ht : Admissible t) (S : Team) :
    raw t b S x ≤ raw t b S y :=
  Finset.prod_le_prod (fun _ _ => (face_range _ _).1) fun i _ => h.on_row ht i

lemma raw_nn (t : Tab) (b : Bool) (G : Team) (z : Roll) :
    0 ≤ raw t b G z := Finset.prod_nonneg fun _ _ => (face_range _ _).1

lemma win_le_raw (t : Tab) (b : Bool) (G : Team) (z : Roll) :
    win t b z ≤ raw t b G z := by
  have hd : Disjoint G Gᶜ := Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_compl.mp h') h
  unfold win
  rw [←Finset.union_compl G,Finset.prod_union hd]
  exact mul_le_of_le_one_right (raw_nn _ _ _ _)
    (Finset.prod_le_one (fun _ _ => (face_range _ _).1) (fun _ _ => (face_range _ _).2))

namespace Arms
variable (r : Arms)
lemma ne : r.d ≠ r.f := by
  intro h
  have hu : 0 < r.d.val.card := by rw [r.d.property];decide
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hu
  exact Finset.disjoint_left.mp r.df hj (h ▸ hj)

def edit (x y : Bool) (z : Roll) : Roll :=
  fun a => if a=r.d then x else if a=r.f then y else z a

def fixRows (t : Tab) (x y : Bool) : Tab :=
  fun i z => t i fun a => if a.val=r.d then x else if a.val=r.f then y else z a

lemma change_row (t : Tab) (x y : Bool) (z : Roll) (i : Player) :
    output (r.fixRows t x y) i z = output t i (r.edit x y z) := rfl

lemma external (t : Tab) (b x y : Bool) (z : Roll) :
    raw (r.fixRows t x y) b r.e.valᶜ z = raw t b r.e.valᶜ (r.edit x y z) := rfl

lemma same_except (t : Tab) (x y u v : Bool) :
    ∀ i ∉ r.e.val, i ∉ r.g.val → r.fixRows t x y i = r.fixRows t u v i := by
  intro i he hg
  obtain ⟨hd,hf⟩ := r.ext i he hg
  funext z
  unfold fixRows
  congr 1
  funext a
  have hn : a.val ≠ r.d := fun h => hd (h ▸ a.property)
  have hm : a.val ≠ r.f := fun h => hf (h ▸ a.property)
  simp [hn,hm]

def col (t : Tab) (b x y : Bool) := raw (r.fixRows t x y) b r.e.valᶜ
def meanCol (t : Tab) (p : Bias) (b x y : Bool) := avg p (r.col t b x y)

lemma col_ignore (t : Tab) (b x y : Bool) :
    Ignores (r.col t b x y) r.d ∧ Ignores (r.col t b x y) r.e ∧ Ignores (r.col t b x y) r.f := by
  refine ⟨?_,raw_ignores _ _ _,?_⟩
  · intro z u he
    have hh : r.edit x y z = r.edit x y u := by
      funext a
      by_cases ha : a=r.d
      · simp [edit,ha]
      · simp [edit,ha,he a ha]
    unfold col
    rw [r.external,r.external,hh]
  · intro z u he
    have hh : r.edit x y z = r.edit x y u := by
      funext a
      by_cases ha : a=r.f
      · simp [edit,ha]
      · simp [edit,ha,he a ha]
    unfold col
    rw [r.external,r.external,hh]

lemma col_self (t : Tab) (b : Bool) (z : Roll) :
    r.col t b (z r.d) (z r.f) z = raw t b r.e.valᶜ z := by
  have he : r.edit (z r.d) (z r.f) z=z := by
    funext a
    by_cases hd : a=r.d
    · simp [edit,hd]
    by_cases hf : a=r.f
    · simp [edit,hf,r.ne.symm]
    · simp [edit,hd,hf]
  rw [col,r.external,he]

lemma col_top (ht : Admissible t) (b u v : Bool) (z : Roll) :
    r.col t b u v z ≤ r.col t b b b z := by
  unfold col
  rw [r.external,r.external]
  apply Towards.on_team _ ht
  intro d
  by_cases hd : d=r.d
  · simp [edit,hd]
  by_cases hf : d=r.f <;> simp [edit,hd,hf]

lemma col_mul (t : Tab) (b u v : Bool) (z : Roll) :
    r.col t b u u z * r.col t b v v z = r.col t b u v z * r.col t b v u z := by
  unfold col raw
  rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hd : i ∈ r.d.val
  · have hf := Finset.disjoint_left.mp r.df hd
    have he (x y : Bool) : output (r.fixRows t x x) i z = output (r.fixRows t x y) i z := by
      unfold output fixRows
      congr 1
      funext a
      simp only [if_neg (show a.val≠r.f from fun h => hf (h ▸ a.property))]
    rw [he u v,he v u]
  · have he (x y : Bool) : output (r.fixRows t x x) i z = output (r.fixRows t y x) i z := by
      unfold output fixRows
      congr 1
      funext a
      simp only [if_neg (show a.val≠r.d from fun h => hd (h ▸ a.property))]
    rw [he u v,he v u,mul_comm]

lemma super_col (ht : Admissible t) (p : Bias) (b a : Bool) :
    r.meanCol t p b b a + r.meanCol t p b a b ≤
    r.meanCol t p b b b + r.meanCol t p b a a := by
  unfold meanCol
  rw [←avg_add,←avg_add]
  apply avg_mono
  intro z
  have hu := r.col_top ht b b a z
  have hv := r.col_top ht b a b z
  have hn : 0 ≤ r.col t b a a z := raw_nn _ _ _ _
  rcases lt_or_ge 0 (r.col t b b b z) with hp|hp
  · apply le_of_mul_le_mul_left _ hp
    linarith only [r.col_mul t b b a z,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
  · linarith only [hu,hv,hp,hn]

lemma mean_top (ht : Admissible t) (p : Bias) (b u v : Bool) :
    r.meanCol t p b u v ≤ r.meanCol t p b b b := avg_mono p (r.col_top ht b u v)

end Arms
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
