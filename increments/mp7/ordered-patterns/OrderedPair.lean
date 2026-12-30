import OrderedBlock

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Ordered
open BinaryReduction (I)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F G : Kernel ι} {i j : ι}

lemma other_bit (h : i≠j) (p : Bias ι) (a : I) (c : Bool) (F : Kernel ι) :
    avg (Function.update p i a)
      (F ∘ fun z => Function.update (Function.update z i c) j (z i)) =
      avg (Function.update p j a) (F ∘ setBit i c) := by
  rw [Cell.refresh,Cell.refresh]
  simp only [Function.comp_apply,Function.update_self,Function.update_idem,setBit]
  rw [show (fun z => F (Function.update (Function.update z j true) i c))=
      fun z => F (Function.update (Function.update z i c) j true) by
    funext z;rw [Function.update_comm h.symm]]
  rw [show (fun z => F (Function.update (Function.update z j false) i c))=
      fun z => F (Function.update (Function.update z i c) j false) by
    funext z;rw [Function.update_comm h.symm]]

lemma pinned {j : ι} (p : Bias ι) (a : I) (b c : Bool) (F : Kernel ι) :
    avg (Function.update p i a) (F ∘ fun z => Function.update (Function.update z i b) j c) =
      avg (Cell.pin p i b) (F ∘ setBit j c) := by
  rw [Cell.refresh,Cell.fixed]
  simp only [Function.comp_apply,Function.update_idem,setBit]
  ring

def Improves (p q : Bias ι) (F G : Kernel ι) (u : Roll ι → Roll ι) :=
  avg p F ≤ avg q (F ∘ u) ∧ avg p G ≤ avg q (G ∘ u)

theorem pair (p : Bias ι) (h : i≠j) (hf : Monotone F) (G : Kernel ι) :
    (∃ a : I, Improves p (Function.update p i a) F G (equal i j)) ∨
    (∃ (a : I) (b : Bool), Improves p (Function.update p i a) F G (setBit j b)) ∨
    (∃ (a : I) (b : Bool), Improves p (Function.update p j a) F G (setBit i b)) := by
  obtain ⟨u,v,a,hu,h1,h2⟩ := block p (Finset.mem_insert_self i {j}) F G hf
  rcases pair_forms h hu with he|⟨b,he⟩|⟨b,he⟩|⟨b,c,he⟩
  · rw [he] at h1 h2
    exact .inl ⟨a,h1,h2⟩
  · rw [he] at h1 h2
    exact .inr (.inl ⟨a,b,h1,h2⟩)
  · rw [he,other_bit h] at h1 h2
    exact .inr (.inr ⟨a,b,h1,h2⟩)
  rw [he,pinned] at h1 h2
  exact .inr (.inl ⟨if b then 1 else 0,c,h1,h2⟩)

omit [Fintype ι] in
theorem same_mono (i j : ι) : Monotone (equal i j) := by
  intro x y h k
  by_cases hk : k=j
  · simpa [equal,hk] using h i
  simpa [equal,hk] using h k

omit [Fintype ι] in
theorem pin_mono (i : ι) (b : Bool) : Monotone (setBit i b) := by
  intro x y h k
  by_cases hk : k=i
  · simp [setBit,hk]
  simpa [setBit,hk] using h k

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Ordered
