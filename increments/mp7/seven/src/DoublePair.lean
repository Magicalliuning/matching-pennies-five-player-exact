import GateCore
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Opposition
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p q : Bias} {r : Triangle} {t t' : Tab} {i l : Player} {S : Team}
  {d e f : Axis} {b c : Bool} {x y w : ℝ}

lemma cut_copy (ht : Disjoint d.val e.val) (t : Tab) (b : Bool) (z : Roll) :
    raw (copyAt t e) b d.valᶜ z=lamp e b z * raw t b (d.val ∪ e.val)ᶜ z := by
  have he : d.valᶜ=e.val ∪ (d.val ∪ e.val)ᶜ := by
    ext i
    simp only [Finset.mem_compl,Finset.mem_union]
    constructor
    · tauto
    rintro (hi|hi)
    · exact Finset.disjoint_right.mp ht hi
    tauto
  have hn : Disjoint e.val (d.val ∪ e.val)ᶜ :=
    Finset.disjoint_left.mpr (fun _ hi hj => (Finset.mem_compl.mp hj)
      (Finset.mem_union.mpr (.inr hi)))
  unfold raw
  rw [he,Finset.prod_union hn]
  congr 1
  · have h (i : Player) (hi : i ∈ e.val) :
        face b (output (copyAt t e) i z)=lamp e b z := by
      rw [copyAt_in t hi]
      cases b <;> cases h0 : z e <;> simp [face,lamp,h0]
    rw [Finset.prod_congr rfl h,Finset.prod_const,e.property]
    cases h : z e <;> cases b <;> norm_num [lamp,h]
  refine Finset.prod_congr rfl fun i hi => ?_
  have h : i∉e.val := fun h => (Finset.mem_compl.mp hi) (Finset.mem_union.mpr (.inr h))
  simp [copyAt,output,h]

lemma double_pay (ht : Disjoint d.val e.val) (t : Tab) (p : Bias) (b : Bool) (s u : I) :
    winMass (copyAt (copyAt t e) d) b (Function.update (Function.update p e u) d s) =
    prob s b*prob u b*avg p (raw t b (d.val ∪ e.val)ᶜ) := by
  rw [copy_pay,funext (cut_copy ht t b)]
  have hi : Ignores (raw t b (d.val ∪ e.val)ᶜ) e := by
    apply (raw_sees _ _ _).omit
    exact Finset.disjoint_left.mpr (fun _ h1 h2 =>
      (Finset.mem_compl.mp h1) (Finset.mem_union.mpr (.inr h2)))
  rw [pin_mass_eq,pin_relabel _ _ _ _ hi,hi.change,Function.update_self,mul_assoc]

lemma decodes (d : Axis) (t : Tab) (p : Bias) : Decodes (copyAt t d) p d := by
  intro b z hz
  have hh := hz.2
  rw [copy_factor] at hh
  by_contra he
  simp [lamp,he] at hh

theorem refusal (ht : Least p t (value 7) w) (hd : d∈live p) (he : e∈live p)
    (ha : Disjoint d.val e.val) (hn : ¬Isolated p d)
    (hx : x∈Set.Ioo (0:ℝ) 1) (hy : y∈Set.Ioo (0:ℝ) 1)
    (hh : value 7≤x*y*avg p (raw t b (d.val ∪ e.val)ᶜ)) :
    (1-x)*(1-y)*avg p (raw t (!b) (d.val ∪ e.val)ᶜ)<value 7 := by
  obtain ⟨s,hs,hs'⟩ := vary_bias b hx
  obtain ⟨u,hu,hu'⟩ := vary_bias b hy
  let q := Function.update (Function.update p e u) d s
  have h1 := keep_live he hu'
  have h2 : live q=live p :=
    (keep_live (a:=d) (p:=Function.update p e u) (by rw [h1];exact hd) hs').trans h1
  have hH : value 7≤winMass (copyAt (copyAt t e) d) b q := by
    unfold q
    rw [double_pay ha,hs,hu]
    exact hh
  by_contra! hT
  have hT' : value 7≤winMass (copyAt (copyAt t e) d) (!b) q := by
    unfold q
    rw [double_pay ha,inv_prob,inv_prob,hs,hu]
    exact hT
  obtain ⟨z,hz⟩ := optimal_change ht (copyAt_adm (copyAt_adm ht.admissible _) _) h2 hH hT'
  have hI := (decodes d (copyAt t e) q).isolated hz
  unfold Isolated at hI
  rw [h2] at hI
  exact hn hI


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Opposition
