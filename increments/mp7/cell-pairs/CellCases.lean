import CellChoice
import RewireFive
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Cell
open BinaryReduction (I)
noncomputable section

lemma six {P : Word → Word → Prop}
    (h32 : P 3 2) (h31 : P 3 1) (h30 : P 3 0) (h21 : P 2 1) (h20 : P 2 0) (h10 : P 1 0) :
    ∀ x y, y<x → P x y := by
  intro x y h
  fin_cases x <;> fin_cases y <;> first | assumption | (exfalso; revert h; decide)

variable {i j : Fin 8} {F G : Kernel (Fin 8)} {e : Fin 8 → Die 5}

def replace (e : Fin 8 → Die 5) (a b : Fin 8) := Function.update e a (e b)

lemma seven (e : Fin 8 → Die 5) {a b : Fin 8} (h : a≠b) :
    (Finset.univ.image (replace e a b)).card≤7 := by
  have hu : Finset.univ.image (replace e a b)⊆(Finset.univ.erase a).image e := by
    intro d hd
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
    by_cases hi : i=a
    · exact Finset.mem_image.mpr ⟨b,Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩,
        by simp [replace,hi]⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩,
      (Function.update_of_ne hi _ _).symm⟩
  have he := (Finset.card_le_card hu).trans Finset.card_image_le
  rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,Fintype.card_fin] at he

lemma drop (h : i≠j) (he : Resolves e Finset.univ F G)
    (hf : ∀ z, F z≤1) (hg : ∀ z, G z≤1)
    (x y : Word) (hd : fst x=fst y ∨ snd x=snd y) :
    Safe (F ∘ reduce i j x y) (G ∘ reduce i j x y) := by
  have sep (u v : Roll (Fin 8)) (hu : 0<(F ∘ reduce i j x y) u)
      (hv : 0<(G ∘ reduce i j x y) v) (a : Fin 5) (ha : a∈(Finset.univ : Finset (Fin 5))) :
      ∃ d, a∈(e d).val ∧ reduce i j x y u d≠reduce i j x y v d :=
    he _ _ hu hv a ha
  intro p k t w hw
  rcases hd with hx|hy
  · refine rewire_five p (e:=replace e i j) ?_ (fun z => hf _) (fun z => hg _) t (seven e h) hw
    intro u v hu hv a ha
    obtain ⟨d,h1,h2⟩ := sep u v hu hv a ha
    by_cases hd : d=i
    · exfalso
      subst d
      apply h2
      cases h3 : u i <;> cases h4 : v i <;> simp [reduce,setWord,h,h3,h4,hx]
    by_cases hd' : d=j
    · subst d
      refine ⟨i,by simpa [replace] using h1,fun h0 => h2 ?_⟩
      simp [reduce,setWord,h0]
    exact ⟨d,by simpa [replace,hd] using h1,by simpa [reduce,setWord,hd,hd'] using h2⟩
  refine rewire_five p (e:=replace e j i) ?_ (fun z => hf _) (fun z => hg _) t (seven e h.symm) hw
  intro u v hu hv a ha
  obtain ⟨d,h1,h2⟩ := sep u v hu hv a ha
  by_cases hd : d=j
  · exfalso
    subst d
    apply h2
    cases h3 : u i <;> cases h4 : v i <;> simp [reduce,setWord,h3,h4,hy]
  by_cases hd' : d=i
  · subst d
    refine ⟨i,by simpa [replace,h] using h1,fun h0 => h2 ?_⟩
    simp [reduce,setWord,h0,h]
  exact ⟨d,by simpa [replace,hd] using h1,by simpa [reduce,setWord,hd,hd'] using h2⟩

theorem two_cases (h : i≠j) (he : Resolves e Finset.univ F G)
    (hf : ∀ z, F z≤1) (hg : ∀ z, G z≤1)
    (same : Safe (F ∘ reduce i j 3 0) (G ∘ reduce i j 3 0))
    (opposite : Safe (F ∘ reduce i j 2 1) (G ∘ reduce i j 2 1)) : Safe F G := by
  apply split h
  refine six (P:=fun x y => Safe (F ∘ reduce i j x y) (G ∘ reduce i j x y))
    ?_ ?_ same opposite ?_ ?_ <;> apply drop h he hf hg <;> decide

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Cell
