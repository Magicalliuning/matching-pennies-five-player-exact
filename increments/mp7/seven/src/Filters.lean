import Screen
/-! Test any events on the arms that remain private after removing
a pair. The events need not be required by the original wins. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

def filtered (t : Tab) (R : Local 7) (b : Bool) (S : Team) : Kernel := fun z =>
  ∏ i ∈ S, person t b i z * R i z
def localRate (t : Tab) (R : Local 7) (b : Bool) (S : Team) (p : Bias) (i : Player)
    (z : Roll) :=
  avg p (fun y => person t b i (patch (internal S) y z)*R i y)

structure Filters (S : Team) (R : Local 7) : Prop where
  valid : Valid R
  ext : ∀ i ∈ S, Uses (extAt S i) (R i)

variable {S : Team} {R G : Local 7} {t : Tab} {p q : Bias} {b : Bool} {d : Axis} {w : ℝ}

lemma Filters.average (h : Filters S R) (t : Tab) (p : Bias) (b : Bool) :
    avg p (filtered t R b S) =
      avg p (fun z => ∏ i ∈ S, localRate t R b S p i z) := by
  rw [←patch_avg (internal S) p (filtered t R b S),avg_comm p]
  apply congrArg (avg p)
  funext z
  let F : Local 7 := fun i y => person t b i (patch (internal S) y z)*R i y
  have he (y : Roll) : filtered t R b S (patch (internal S) y z)=∏ i ∈ S, F i y := by
    apply Finset.prod_congr rfl
    intro i hi
    exact congrArg (fun u => person t b i (patch (internal S) y z)*u)
      (h.ext i hi _ _ (fun a ha => by simp [patch,(Finset.mem_filter.mp ha).2.2]))
  have hu (i : Player) (hi : i ∈ S) : Uses (extAt S i) (F i) := by
    intro x y hh
    unfold F person
    rw [h.ext i hi x y hh,output_ext hh]
  simp only [he]
  exact subset_indep p S S (Finset.Subset.refl _) F hu

lemma clipped_lift {u x a y : ℝ} (hx : 0 ≤ x) (hu : u ≤ x) (ha : u ≤ a) (hy : y ≤ a) :
    u ≤ a*clipped x y := by
  unfold clipped
  split
  · rwa [mul_one]
  · next h =>
    have hp : 0 < y := hx.trans_lt (not_le.mp h)
    rw [←mul_div_assoc,le_div_iff₀ hp]
    exact mul_le_mul hu hy hp.le hx |>.trans_eq (mul_comm _ _)

lemma Filters.boost (h : Filters S R) (t : Tab) (p q : Bias) (b : Bool)
    (hm : ∀ i ∈ S, marginal q G i ≤ marginal p R i) :
    avg p (filtered t R b S) ≤ (∏ i ∈ S, marginal p R i) *
      joint p S (boosted (screen t p b S) (marginal q G)) := by
  rw [h.average,joint,←avg_left]
  apply avg_mono
  intro z
  rw [←Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun i _ => avg_nonneg
    (fun y => mul_nonneg (face_range _ _).1 (h.valid.bound i y).1) _) ?_
  intro i hi
  exact clipped_lift (screen_valid t p b S |>.bound i z).1
    (avg_mono p (fun y => mul_le_of_le_one_right (face_range _ _).1 (h.valid.bound i y).2))
    (avg_mono p (fun y => mul_le_of_le_one_left (h.valid.bound i y).1 (face_range _ _).2))
    (hm i hi)

lemma Filters.ignores (h : Filters d.valᶜ R) (t : Tab) (b : Bool) :
    Uses ({d} : Finset Axis)ᶜ (filtered t R b d.valᶜ) := by
  intro x y hxy
  apply Finset.prod_congr rfl
  intro i hi
  have he (a : Axis) (ha : i ∈ a.val) : x a=y a :=
    hxy a (by simp only [Finset.mem_compl,Finset.mem_singleton];
              exact fun hh => (Finset.mem_compl.mp hi) (hh ▸ ha))
  have hu : R i x=R i y := h.ext i hi _ _ (fun a ha => he a (Finset.mem_filter.mp ha).2.1)
  rw [hu]
  unfold person output
  congr 3
  funext a
  exact he a.val a.property

def portionWin (t : Tab) (p : Bias) (d : Axis) (b : Bool) (R : Local 7) :=
  avg p (fun z => win t b z * (lamp d b z * ∏ i ∈ d.valᶜ, R i z))

lemma Filters.portion (h : Filters d.valᶜ R) (t : Tab) (p : Bias) (b : Bool) :
    portionWin t p d b R ≤ prob (p d) b * avg p (filtered t R b d.valᶜ) := by
  have hd : Disjoint ({d} : Finset Axis) ({d} : Finset Axis)ᶜ :=
    Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_compl.mp hj) hi
  rw [←lamp_mass,←(lamp_uses d b).indep (h.ignores t b) hd]
  apply avg_mono
  intro z
  have hh : 0 ≤ lamp d b z * ∏ i ∈ d.valᶜ, R i z :=
    mul_nonneg (lamp_range _ _ _).1 (Finset.prod_nonneg fun i _ => (h.valid.bound i z).1)
  refine (mul_le_mul_of_nonneg_right (win_le_raw t b d.valᶜ z) hh).trans_eq ?_
  unfold filtered raw person
  rw [Finset.prod_mul_distrib]
  ring

theorem Filters.guard (h : Filters d.valᶜ R) (t : Tab) (p q : Bias) (b : Bool)
    (hG : Valid G) (hg : ∀ i ∈ d.valᶜ, Monotone (G i))
    (hm : ∀ i ∈ d.valᶜ, marginal q G i ≤ marginal p R i) :
    (avg p (raw t (!b) d.valᶜ)-value 7) *
      (portionWin t p d b R * joint q d.valᶜ G) ≤
      value 7*avg p (raw t (!b) d.valᶜ) *
        (prob (p d) b * ∏ i ∈ d.valᶜ, marginal p R i) := by
  have hz := prob_nonneg (p d) b
  have ha : 0 ≤ ∏ i ∈ d.valᶜ, marginal p R i :=
    Finset.prod_nonneg fun i _ => avg_nonneg (fun z => (h.valid.bound i z).1) _
  have hu := (h.portion t p b).trans (mul_le_mul_of_nonneg_left (h.boost t p q b hm) hz)
  have hv := mul_le_mul_of_nonneg_right (boost_guard t p q b d hG hg) (mul_nonneg hz ha)
  have hv0 : 0 < value 7 := lt_trans (by norm_num [Vlo]) lower_numeric
  have ht : 0 ≤ avg p (raw t (!b) d.valᶜ) := avg_nonneg (fun _ => raw_nn _ _ _ _) _
  have hG0 := joint_nn hG q d.valᶜ
  rcases le_total (value 7) (avg p (raw t (!b) d.valᶜ)) with h1|h1
  · linarith only [hv,mul_le_mul_of_nonneg_right hu (mul_nonneg (sub_nonneg.mpr h1) hG0)]
  · have h0 : 0 ≤ portionWin t p d b R :=
      avg_nonneg (fun z => mul_nonneg (Finset.prod_nonneg fun _ _ => (face_range _ _).1)
        (mul_nonneg (lamp_range _ _ _).1 (Finset.prod_nonneg fun i _ => (h.valid.bound i z).1))) _
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) (mul_nonneg h0 hG0))
      (mul_nonneg (mul_nonneg hv0.le ht) (mul_nonneg hz ha))

theorem Filters.forced (h : Filters d.valᶜ R) (ht : Least p t (value 7) w)
    (hl : d ∈ live p) (hd : Forces t p d b)
    (hG : Valid G) (hg : ∀ i ∈ d.valᶜ, Monotone (G i))
    (hm : ∀ i ∈ d.valᶜ, marginal q G i ≤ marginal p R i) :
    side w b * (portionWin t p d b R * joint q d.valᶜ G) ≤
      value 7*(prob (p d) b * ∏ i ∈ d.valᶜ, marginal p R i) := by
  have hu := h.guard t p q b hG hg hm
  have he := hd.cost hl ht
  have hx : 0 < avg p (raw t (!b) d.valᶜ) :=
    pos_of_mul_pos_right ((lt_trans (by norm_num [Vlo]) lower_numeric).trans_eq he.symm)
      (by rw [←side_inv];exact (side_pos ht.weight _).le)
  apply le_of_mul_le_mul_right _ hx
  linarith only [hu,congrArg (fun x => x*(portionWin t p d b R * joint q d.valᶜ G)) he]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
