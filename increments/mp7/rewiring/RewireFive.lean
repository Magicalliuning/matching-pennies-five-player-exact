import Rewire

/-! Place five new rows inside a game of any odd size at least five.
Repetitions among the assigned pairs are allowed. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles
open BinaryReduction (I)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n k : ℕ} {F G : Kernel ι} {e : ι → Die 5}

def push (v : Fin 5 ↪ Fin n) (d : Die 5) : Die n :=
  ⟨d.val.map v,by rw [Finset.card_map,d.property]⟩

omit [Fintype ι] [DecidableEq ι] in
lemma transport (v : Fin 5 ↪ Fin n) (h : Resolves e Finset.univ F G) :
    Resolves (push v ∘ e) (Finset.univ.map v) F G := by
  intro x y hx hy i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨l,hl,he⟩ := h x y hx hy j (Finset.mem_univ _)
  exact ⟨l,Finset.mem_map.mpr ⟨j,hl,rfl⟩,he⟩

theorem rewire_five (p : Bias ι) (he : Resolves e Finset.univ F G)
    (hF : ∀ z,F z≤1) (hG : ∀ z,G z≤1) (a : I)
    (hsize : (Finset.univ.image e).card≤7)
    {w : ℝ} (hw : IsGreatest (groupPairsValues (k+1)) w) :
    min ((a:ℝ)^k * avg p F) ((1-(a:ℝ))^k * avg p G) ≤ w := by
  let v : Fin 5 ↪ Fin (5+2*k) := ⟨fun i => ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have h5 : (Finset.univ.map v).card=5 := by simp
  have hu : (Finset.univ.image (push v ∘ e)).card ≤7 := by
    rw [←Finset.image_image]
    exact Finset.card_image_le.trans hsize
  apply seven_links p (transport v he) hF hG a (by omega) h5 hu
  rwa [show (5+2*k-3)/2=k+1 by omega]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles
