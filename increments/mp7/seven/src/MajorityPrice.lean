import MajorityCylinder
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Majority
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {p : Bias} {t : Tab} {i j k l : Player} {w : ℝ} {b : Bool} {S : Team}

open Classical in
def changed (p : Bias) : Bias := fun d =>
  if h : Mid (p d) then ⟨skew (p d),by
    unfold skew
    constructor <;> linarith only [h.1,h.2]⟩ else p d

lemma changed_eq (d : Axis) (h : Mid (p d)) (b : Bool) :
    prob (changed p d) b=skew (prob (p d) b) := by
  rw [changed,dif_pos h]
  cases b <;> simp [prob,skew]
  ring

lemma dormant (d : Axis) (hd : d∉live p) (b : Bool) :
    prob (p d) b=0 ∨ prob (changed p d) b=1 := by
  have h : ¬ Mid (p d) := fun hm => hd (mem_live.mpr
    ⟨by linarith only [hm.1],by linarith only [hm.2]⟩)
  rw [changed,dif_neg h]
  rw [mem_live] at hd
  have hu : (p d:ℝ)=0 ∨ (p d:ℝ)=1 := by
    rcases (p d).property.1.eq_or_lt with e|e
    · exact .inl e.symm
    exact .inr (le_antisymm (p d).property.2 (le_of_not_gt (fun h => hd ⟨e,h⟩)))
  cases b <;> rcases hu with he|he <;> simp [prob,he]

lemma cmp (T : Triple p i j k l) (b : Bool) (hs : S⊆nbrs i) (hp : 0<comparison p i b S) :
    comparison (changed p) i b S =
      denom (prob (p (spoke i j)) b) (prob (p (spoke i k)) b)
        (prob (p (spoke i l)) b) (has S j) (has S k) (has S l) := by
  classical
  let V : Team := {j,k,l}
  have hr : comparison (changed p) i b S=comparison (changed p) i b (V.filter (·∈S)) := by
    symm
    apply Finset.prod_subset (fun _ h => (Finset.mem_filter.mp h).2)
    intro a ha hh
    have h0 : a∉V := fun h => hh (Finset.mem_filter.mpr ⟨h,ha⟩)
    have h1 : spoke i a ∉ live p := by
      intro hd
      have hz : Link p i a := ⟨(Finset.mem_erase.mp (hs ha)).1.symm,hd⟩
      have hj : j∈nbrs i := by simp [nbrs,T.first.1.symm]
      have hk : k∈nbrs i := by simp [nbrs,T.second.1.symm]
      have hl : l∈nbrs i := by simp [nbrs,T.third.1.symm]
      rcases T.all _ hz.ports with h|h|h
      · exact h0 (by simp [V,spoke_unique (hs ha) hj h])
      · exact h0 (by simp [V,spoke_unique (hs ha) hk h])
      exact h0 (by simp [V,spoke_unique (hs ha) hl h])
    exact (dormant _ h1 b).resolve_left fun he => hp.ne' (Finset.prod_eq_zero ha he)
  rw [hr,comparison,Finset.prod_filter]
  unfold V
  rw [Finset.prod_insert (by simp [T.jk,T.jl]),Finset.prod_insert (by simp [T.kl]),
    Finset.prod_singleton,changed_eq _ T.x,changed_eq _ T.y,changed_eq _ T.z]
  simp [denom,has,mul_assoc]

lemma skew_pos {x : ℝ} (hx : Mid x) : 0<skew x := by unfold skew;linarith only [hx.1]

lemma cmp_pos (T : Triple p i j k l) (b : Bool) (hs : S⊆nbrs i) (hp : 0<comparison p i b S) :
    0<comparison (changed p) i b S := by
  rw [cmp T b hs hp]
  have h0 (d : Axis) (hd : Mid (p d)) : 0<skew (prob (p d) b) := by
    apply skew_pos
    cases b <;> simp only [prob,Bool.false_eq_true,↓reduceIte] <;>
      constructor <;> linarith only [hd.1,hd.2]
  have h1 := h0 _ T.x
  have h2 := h0 _ T.y
  have h3 := h0 _ T.z
  unfold denom
  split_ifs <;> positivity

def fee (t : Tab) (p : Bias) (i : Player) (b : Bool) (S : Team) :=
  (cylinder t p i b S)^2/comparison (changed p) i b S

lemma maxima (T : Triple p i j k l) (t : Tab) (b : Bool) :
    ∃ S⊆nbrs i, LocalBound t p (changed p) i b (fee t p i b S) := by
  obtain ⟨S,hS,hm⟩ := Finset.exists_max_image ((nbrs i).powerset) (fee t p i b)
    ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have h0 : 0≤fee t p i b S := div_nonneg (sq_nonneg _) (Soft.cmp_in _ _ _ _).1
  refine ⟨S,Finset.mem_powerset.mp hS,h0,?_⟩
  intro V hV
  have hc := cyl_range t p b hV
  rcases (hc.1.trans hc.2).eq_or_lt with he|he
  · rw [le_antisymm (hc.2.trans_eq he.symm) hc.1,zero_pow (by decide : 2≠0)]
    exact mul_nonneg (Soft.cmp_in _ _ _ _).1 h0
  have hg := (div_le_iff₀ (cmp_pos T b hV he)).mp (hm _ (Finset.mem_powerset.mpr hV))
  rw [mul_comm];exact hg

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Majority
