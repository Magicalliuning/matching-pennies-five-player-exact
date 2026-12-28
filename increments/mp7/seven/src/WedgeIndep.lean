import WedgeSignal
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

lemma avg_comm (p : Bias) (g : Roll → Roll → ℝ) :
    avg p (fun x => avg p (fun y => g x y)) = avg p (fun y => avg p (fun x => g x y)) := by
  unfold avg
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _

lemma avg_bern (p : Bias) (r : ℝ) (g : Roll → Bool → ℝ) :
    avg p (fun z => bern r (g z)) = bern r (fun b => avg p (fun z => g z b)) := by
  unfold bern
  rw [avg_law]

def Read {α : Type} (S : Finset Axis) (F : Roll → α) : Prop :=
  ∀ x y, (∀ d ∈ S, x d = y d) → F x = F y

lemma Read.fresh {α : Type} {S : Finset Axis} {F : Roll → α}
    (hf : Read S F) (x y : Roll) : F (patch S x y) = F y := by
  apply hf
  intro d hd
  simp [patch,hd]

lemma Read.out {α : Type} {S T : Finset Axis} {F : Roll → α}
    (hf : Read S F) (hd : Disjoint S T) (x y : Roll) : F (patch T x y) = F x := by
  apply hf
  intro d hs
  simp [patch,Finset.disjoint_left.mp hd hs]

lemma factor3 {α β γ : Type} (p : Bias) {S T R : Finset Axis}
    {F : Roll → α} {G : Roll → β} {H : Roll → γ} (hF : Read S F) (hG : Read T G)
    (hH : Read R H) (h1 : Disjoint S T) (h2 : Disjoint T R) (h3 : Disjoint R S)
    (g : α → β → γ → ℝ) :
    avg p (fun z => g (F z) (G z) (H z)) =
      avg p (fun w => avg p (fun v => avg p (fun u => g (F u) (G v) (H w)))) := by
  rw [← patch_avg R p (fun z => g (F z) (G z) (H z))]
  simp only [hF.out h3.symm,hG.out h2,hH.fresh]
  rw [avg_comm]
  congr 1
  funext w
  rw [← patch_avg S p (fun z => g (F z) (G z) (H w))]
  simp only [hF.fresh,hG.out h1.symm]

def along (x y : ℝ) (A : Bool → ℝ) (B : Rule) (C : Bool → ℝ) :=
  bern x fun u => bern y fun v => A u * flag (B u v) * C v

namespace Triangle
variable (r : Triangle) {t : Tab} (ht : Admissible t) (p : Bias) (b : Bool)

lemma row_readset (i : Player) (d e : Axis) :
    Read (extAt r.team i) (r.row t b i d e) := by
  intro x y h
  funext a c
  unfold row
  rw [output_ext h]

lemma internal_edges :
    r.d ∈ internal r.team ∧ r.e ∈ internal r.team ∧ r.f ∈ internal r.team := by
  obtain ⟨hd,he,hf⟩ := r.edges
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  · rw [hd]; intro j hj; simp [team] at hj ⊢; tauto
  · rw [he]; intro j hj; simp [team] at hj ⊢; tauto
  · rw [hf]; intro j hj; simp [team] at hj ⊢; tauto

lemma fixed_row {i : Player} {d e : Axis} {z y : Roll} {a : Axis} (ha : a ∈ internal r.team)
    (h : ∀ j ≠ a, z j=y j) : r.row t b i d e z = r.row t b i d e y := by
  apply r.row_readset
  intro j hj
  apply h
  rintro rfl
  exact (Finset.mem_filter.mp hj).2.2 ha

lemma patch_update (G : Team) (z : Roll) {d : Axis} (hd : d ∈ internal G) (x : Bool) :
    patch (internal G) z (Function.update z d x) = Function.update z d x := by
  funext j
  by_cases h : j = d
  · subst j;simp [patch,hd]
  · simp [patch,h]

include ht in
lemma row_first {i : Player} {d e : Axis} (hde : d ≠ e)
    (hr : r.Two i d e) (he : e ∈ internal r.team) (z : Roll) (x : Bool) :
    flag (r.row t b i d e z (dye b (z d)) x) = responseAt t i e b z x := by
  have h := r.row_read ht b true hde hr z (Function.update z e (dye b x))
  rw [patch_update r.team z he,Function.update_self,Function.update_of_ne hde,dye_invol,
    show dye b true=b by cases b <;> rfl] at h
  exact h.symm

include ht in
lemma row_last {i : Player} {d e : Axis} (hde : d ≠ e)
    (hr : r.Two i d e) (hd : d ∈ internal r.team) (z : Roll) (x : Bool) :
    flag (r.row t b i d e z x (dye b (z e))) = responseAt t i d b z x := by
  have h := r.row_read ht b true hde hr z (Function.update z d (dye b x))
  rw [patch_update r.team z hd,Function.update_self,Function.update_of_ne hde.symm,dye_invol,
    show dye b true=b by cases b <;> rfl] at h
  exact h.symm

include ht in
lemma transfer_along (z v w : Roll) :
    transfer (prob (p r.e) b) (prob (p r.f) b) (r.rowI t b z) (r.rowJ t b v) (r.rowK t b w)
        true (dye b (z r.d)) (dye b (w r.d)) =
      along (prob (p r.e) b) (prob (p r.f) b) (responseAt t r.i r.e b z)
        (r.rowJ t b v) (responseAt t r.k r.f b w) := by
  rw [transfer_entry]
  unfold along rowI rowK
  simp only [colour,↓reduceIte,r.row_first ht b r.distinct.1 r.as_two.1 r.internal_edges.2.1,
    r.row_last ht b r.distinct.2.2 r.as_two.2.2 r.internal_edges.2.2]

def pathSquare (t : Tab) (p : Bias) (b : Bool) :=
  avg p fun w => avg p fun v => avg p fun u =>
    (along (prob (p r.e) b) (prob (p r.f) b) (responseAt t r.i r.e b u)
      (r.rowJ t b v) (responseAt t r.k r.f b w))^2

include ht in
lemma col_to_path :
    colSq t p r.team b ≤ r.pathSquare t p b := by
  let a := prob (p r.d) b
  let x := prob (p r.e) b
  let y := prob (p r.f) b
  let Q (F G H : Rule) := opened a x y F G H true
  have h : colSq t p r.team b ≤
      avg p (fun z => Q (r.rowI t b z) (r.rowJ t b z) (r.rowK t b z)) := by
    unfold colSq ms
    apply avg_mono
    intro z
    have he := r.evaluate ht p b true z
    rw [show dye b true=b by cases b <;> rfl] at he
    rw [he]
    exact triangle_to_path (prob_range _ _) (prob_range _ _) (prob_range _ _)
      (r.ordered_row ht _ _ _ _ _) (r.ordered_row ht _ _ _ _ _) (r.ordered_row ht _ _ _ _ _) _
  refine h.trans_eq ?_
  have hi : r.i ∈ r.team := by simp [team]
  have hj : r.j ∈ r.team := by simp [team]
  have hk : r.k ∈ r.team := by simp [team]
  unfold rowI rowJ rowK
  rw [factor3 p (r.row_readset b r.i r.d r.e) (r.row_readset b r.j r.e r.f)
    (r.row_readset b r.k r.f r.d) (ext_disjoint hi hj r.ij) (ext_disjoint hj hk r.jk)
    (ext_disjoint hk hi r.ki) Q]
  let R (w v u : Roll) (c e : Bool) :=
    (transfer x y (r.rowI t b u) (r.rowJ t b v) (r.rowK t b w) true c e)^2
  have hh (w v : Roll) : avg p (fun u => Q (r.rowI t b u) (r.rowJ t b v) (r.rowK t b w)) =
      bern a (fun e => avg p (fun u => R w v u (dye b (u r.d)) e)) := by
    rw [← avg_bern p a (fun u e => R w v u (dye b (u r.d)) e)]
    apply Eq.symm
    rw [integrate_bit (d:=r.d) p b (fun c u => bern a (R w v u c)) (by
      intro c u u' hu
      simp only [R,rowI,r.fixed_row b r.internal_edges.1 hu])]
    rfl
  have hu : avg p (fun w => avg p (fun v => avg p (fun u =>
      R w v u (dye b (u r.d)) (dye b (w r.d))))) = r.pathSquare t p b := by
    unfold R x y pathSquare
    simp only [r.transfer_along ht p b]
  rw [← hu,integrate_bit (d:=r.d) p b
    (fun e w => avg p (fun v => avg p (fun u => R w v u (dye b (u r.d)) e))) (by
      intro c w w' hw
      simp only [R,rowK,r.fixed_row b r.internal_edges.1 hw])]
  change avg p (fun w => avg p (fun v => avg p (fun u =>
    Q (r.rowI t b u) (r.rowJ t b v) (r.rowK t b w)))) = _
  simp only [hh,avg_bern,a]

end Triangle
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
