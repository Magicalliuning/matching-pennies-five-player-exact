import UniformForce
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ} {d : Axis} {b : Bool} {i j k l : Player} {r : Triangle}

structure Wing (p : Bias) (r : Triangle) (a : Axis) : Prop where
  ld : r.d ∈ live p
  le : r.e ∈ live p
  lf : r.f ∈ live p
  la : a ∈ live p
  ti : Tip p r.i r.j r.k
  tj : Tip p r.j r.i r.k
  center : r.k ∈ a.val
  out_i : r.i ∉ a.val
  out_j : r.j ∉ a.val

lemma Wing.indep (h : Wing p r d) : d ≠ r.d ∧ d ≠ r.e ∧ d ≠ r.f := by
  refine ⟨fun he => h.out_i ?_,fun he => h.out_i ?_,fun he => h.out_j ?_⟩
  · rw [he,r.edges.1];simp
  · rw [he,r.edges.2.1];simp
  · rw [he,r.edges.2.2];simp

lemma three_tips (ht : Admissible t) (r : Triangle)
    (hi : Tip p r.i r.j r.k) (hj : Tip p r.j r.i r.k)
    (hk : Tip p r.k r.i r.j) : r.Covers t p := by
  refine ⟨cross_of_local ht (i:=r.i) ?_,cross_of_local ht (i:=r.j) ?_,
    cross_of_local ht (i:=r.k) ?_⟩
  · intro a ha hie
    have he := hi.sides ha hie
    rw [spoke_symm r.ki] at he
    exact he.symm
  · intro a ha hje
    have he := hj.sides ha hje
    rw [spoke_symm r.ij] at he
    exact he
  · intro a ha hke
    have he := hk.sides ha hke
    rw [spoke_symm r.jk] at he
    exact he.symm

lemma Uniform.wing (h : Uniform p t b) (ht : Least p t (value 7) w)
    (hn : ∀ r : Triangle, ¬r.Covers t p) :
    ∃ (r : Triangle) (d : Axis), Wing p r d ∧
      4/9 < prob (p r.d) b * prob (p r.f) b := by
  obtain ⟨i,j,hm⟩ := min_edge ht b
  obtain ⟨k,ha⟩ := choose_anchor ht hm.1 (h.plain i) (h.plain j) hm.2.1
  let r : Triangle := ⟨i,j,k,ha.ij.1,ha.jk.1,ha.ik.1.symm⟩
  have hi := hm.tip ht h ha
  have hj := (hm.flip ht).tip ht h ha.flip
  have hk : ¬Tip p k i j := fun hh => hn r (three_tips ht.admissible r hi hj hh)
  unfold Tip at hk
  push Not at hk
  obtain ⟨l,hkl,hli,hlj⟩ := hk
  obtain ⟨u,hu⟩ := choose_anchor ht hkl (h.plain k) (h.plain l) ha.deep.2.2
  have hui : u≠i := by
    rintro rfl
    rcases hi l hu.jk.flip with hh|hh
    · exact hlj hh
    · exact hkl.1 hh.symm
  have huj : u≠j := by
    rintro rfl
    rcases hj l hu.jk.flip with hh|hh
    · exact hli hh
    · exact hkl.1 hh.symm
  have h0 := (h.weight_big ht).trans_le
    (hu.two (beyond_mem ha.ik.1 (Ne.symm hli) (Ne.symm hui))
      (beyond_mem ha.jk.1 (Ne.symm hlj) (Ne.symm huj)) ha.ij.1.symm)
  refine ⟨r,spoke k l,⟨ha.ik.flip.2,ha.ij.2,ha.jk.2,hkl.2,hi,hj,?_,?_,?_⟩,?_⟩
  · change k ∈ (spoke k l).val
    simp [spoke,hkl.1]
  · change i ∉ (spoke k l).val
    simp [spoke,hkl.1,ha.ik.1,Ne.symm hli]
  · change j ∉ (spoke k l).val
    simp [spoke,hkl.1,ha.jk.1,Ne.symm hlj]
  · rw [ha.ik.flip.eq,edge_symm p b k j,ha.jk.eq] at h0
    exact h0

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
