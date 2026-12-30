import RowCodec

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
open EightEdge7 SevenEdgeWitData

lemma encode2 {f : Seq 2 → Bool} (hr : Rising f) (he : Essential f) :
    ∃ m∈pool 2, Encodes m f := by
  let F := fun x y => f ![x, y]
  refine ⟨mask2Of F,mask2Of_mem_f2List ?_ ?_ ?_,?_⟩
  · intro x x' y y' hx hy h
    exact hr ![x, y] ![x', y'] (by intro j;fin_cases j <;> first | exact hx | exact hy) h
  · obtain ⟨z,h⟩ := he 0
    refine ⟨z 1,?_⟩
    have hv (b : Bool) : Function.update z 0 b=![b, z 1] := by
      funext j
      fin_cases j <;> rfl
    rw [hv,hv] at h
    exact h
  · obtain ⟨z,h⟩ := he 1
    refine ⟨z 0,?_⟩
    have hv (b : Bool) : Function.update z 1 b=![z 0, b] := by
      funext j
      fin_cases j <;> rfl
    rw [hv,hv] at h
    exact h
  intro z
  have hh : key z = 1 * (if z 0 then 1 else 0) + 2 * (if z 1 then 1 else 0) := by
    simp only [key]
    ring_nf
    rfl
  rw [hh,one_mul,mask2Of_testBit]
  unfold F
  congr 1
  funext i
  fin_cases i <;> rfl

lemma encode3 {f : Seq 3 → Bool} (hr : Rising f) (he : Essential f) :
    ∃ m∈pool 3, Encodes m f := by
  let F := fun x y z => f ![x, y, z]
  refine ⟨mask3Of F,mask3Of_mem_f3List ?_ ?_ ?_ ?_,?_⟩
  · intro x x' y y' z z' hx hy hz h
    exact hr ![x, y, z] ![x', y', z'] (by intro j;fin_cases j <;> first | exact hx | exact hy | exact hz) h
  · obtain ⟨z,h⟩ := he 0
    refine ⟨z 1,z 2,?_⟩
    have hv (b : Bool) : Function.update z 0 b=![b, z 1, z 2] := by
      funext j
      fin_cases j <;> rfl
    rw [hv,hv] at h
    exact h
  · obtain ⟨z,h⟩ := he 1
    refine ⟨z 0,z 2,?_⟩
    have hv (b : Bool) : Function.update z 1 b=![z 0, b, z 2] := by
      funext j
      fin_cases j <;> rfl
    rw [hv,hv] at h
    exact h
  · obtain ⟨z,h⟩ := he 2
    refine ⟨z 0,z 1,?_⟩
    have hv (b : Bool) : Function.update z 2 b=![z 0, z 1, b] := by
      funext j
      fin_cases j <;> rfl
    rw [hv,hv] at h
    exact h
  intro z
  have hh : key z = 1 * (if z 0 then 1 else 0) + 2 * (if z 1 then 1 else 0) + 4 * (if z 2 then 1 else 0) := by
    simp only [key]
    ring_nf
    rfl
  rw [hh,one_mul,mask3Of_testBit]
  unfold F
  congr 1
  funext i
  fin_cases i <;> rfl

lemma encode4 {f : Seq 4 → Bool} (hr : Rising f) (he : Essential f) :
    ∃ m∈pool 4, Encodes m f := by
  let F := fun x y z t => f ![x, y, z, t]
  refine ⟨mask4Of F,mask4Of_mem_f4List ?_ ?_ ?_ ?_ ?_,?_⟩
  · intro x x' y y' z z' t t' hx hy hz ht h
    exact hr ![x, y, z, t] ![x', y', z', t'] (by intro j;fin_cases j <;> first | exact hx | exact hy | exact hz | exact ht) h
  · obtain ⟨z,h⟩ := he 0
    refine ⟨z 1,z 2,z 3,?_⟩
    have hv (b : Bool) : Function.update z 0 b=![b, z 1, z 2, z 3] := by
      funext j
      fin_cases j <;> rfl
    rw [hv,hv] at h
    exact h
  · obtain ⟨z,h⟩ := he 1
    refine ⟨z 0,z 2,z 3,?_⟩
    have hv (b : Bool) : Function.update z 1 b=![z 0, b, z 2, z 3] := by
      funext j
      fin_cases j <;> rfl
    rw [hv,hv] at h
    exact h
  · obtain ⟨z,h⟩ := he 2
    refine ⟨z 0,z 1,z 3,?_⟩
    have hv (b : Bool) : Function.update z 2 b=![z 0, z 1, b, z 3] := by
      funext j
      fin_cases j <;> rfl
    rw [hv,hv] at h
    exact h
  · obtain ⟨z,h⟩ := he 3
    refine ⟨z 0,z 1,z 2,?_⟩
    have hv (b : Bool) : Function.update z 3 b=![z 0, z 1, z 2, b] := by
      funext j
      fin_cases j <;> rfl
    rw [hv,hv] at h
    exact h
  intro z
  have hh : key z = 1 * (if z 0 then 1 else 0) + 2 * (if z 1 then 1 else 0) + 4 * (if z 2 then 1 else 0) + 8 * (if z 3 then 1 else 0) := by
    simp only [key]
    ring_nf
    rfl
  rw [hh,one_mul,mask4Of_testBit]
  unfold F
  congr 1
  funext i
  fin_cases i <;> rfl

theorem encode {d : ℕ} (hd : d=2 ∨ d=3 ∨ d=4) {f : Seq d → Bool}
    (hr : Rising f) (he : Essential f) : ∃ m∈pool d, Encodes m f := by
  rcases hd with rfl|rfl|rfl
  · exact encode2 hr he
  · exact encode3 hr he
  exact encode4 hr he

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
