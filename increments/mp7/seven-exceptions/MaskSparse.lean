import MaskReach

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
open BinaryReduction (I Table)
open BinaryReduction.Rigidity (live)
open Ordered (setBit equal)
open SignedPair (col)
noncomputable section

def small (v : View) :=
  (Finset.univ.filter fun j : Idx => ∃ i : Fin 5,touches (v i) j=true).card ≤ 8

def Earns (F G : Kernel Idx) :=
  ∀ p, ∃ (q : Bias (Die 5)) (u : Table 5), (live q).card≤8 ∧
    avg p F≤col q u Finset.univ true ∧ avg p G≤col q u Finset.univ false

lemma extend {v : View} (h : proper v=true) (hs : small v) :
    ∃ e : Idx → Die 5, (Finset.univ.image e).card≤8 ∧
      ∀ j i, touches (v i) j=true → i∈(e j).val := by
  obtain ⟨u,hu⟩ := legal h
  let S := Finset.univ.filter fun j : Idx => ∃ i,touches (v i) j=true
  have hc : S.card≤8 := hs
  obtain ⟨D,hd,_,hne⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hc (by simp)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0<D.card)
  let e := fun j => if j∈S then u j else u i
  have hb : Finset.univ.image e⊆D.image u := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    by_cases h' : j∈S
    · exact Finset.mem_image.mpr ⟨j,hd h',by simp [e,h']⟩
    exact Finset.mem_image.mpr ⟨i,hi,by simp [e,h']⟩
  refine ⟨e,(Finset.card_le_card hb).trans (Finset.card_image_le.trans_eq hne),?_⟩
  intro k x hx
  have hk : k∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx⟩
  simpa only [e,if_pos hk] using hu k x hx

lemma sparse_leaf {H T : ℕ} {v : View} (h : valid v H T=true) (hs : small v)
    (hf : Monotone (read H)) : Earns (ind ∘ read H) (ind ∘ read T) := by
  simp only [valid,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ := h
  obtain ⟨u,hsmall,hu⟩ := extend h0 hs
  have hc (i : Fin 5) : cut H T (v i)=true := by
    fin_cases i <;> first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
  have he : Resolves u Finset.univ (ind ∘ read H) (ind ∘ read T) := by
    intro x y hx hy i _
    have hX : read H x=true := by by_contra hn; simp [ind,hn] at hx
    have hY : read T y=true := by by_contra hn; simp [ind,hn] at hy
    obtain ⟨j,hj,hx,hy⟩ := cut_sound (hc i) hf x y hX hY
    exact ⟨j,hu _ _ hj,by simp [hx,hy]⟩
  intro p
  have hb (m : ℕ) (x : X) : (ind ∘ read m) x≤1 := by
    cases hx : read m x <;> simp [ind,hx]
  obtain ⟨q,t,hq,hH,hT⟩ := rewire p he (hb _) (hb _)
  exact ⟨q,t,(Finset.card_le_card hq).trans hsmall,hH,hT⟩

instance (v : View) : Decidable (small v) := by unfold small;infer_instance

def sparse : Proof → Bool
  | .wire a b c d e => decide (small ![a,b,c,d,e])
  | .merge _ _ s l r u v => sparse s && sparse l && sparse r && sparse u && sparse v
  | .order _ _ _ _ _ _ l r => sparse l && sparse r

theorem earns_step {F G : Kernel Idx} (i j : Idx) (h : i≠j) (hf : Monotone F)
    (hs : Earns (F ∘ equal i j) (G ∘ equal i j))
    (hl : ∀ b, Earns (F ∘ setBit i b) (G ∘ setBit i b))
    (hr : ∀ b, Earns (F ∘ setBit j b) (G ∘ setBit j b)) : Earns F G := by
  intro p
  rcases Ordered.pair p h hf G with ⟨a,h1,h2⟩|⟨a,b,h1,h2⟩|⟨a,b,h1,h2⟩
  · obtain ⟨q,t,hq,h3,h4⟩ := hs (Function.update p i a)
    exact ⟨q,t,hq,h1.trans h3,h2.trans h4⟩
  · obtain ⟨q,t,hq,h3,h4⟩ := hr b (Function.update p i a)
    exact ⟨q,t,hq,h1.trans h3,h2.trans h4⟩
  obtain ⟨q,t,hq,h3,h4⟩ := hl b (Function.update p j a)
  exact ⟨q,t,hq,h1.trans h3,h2.trans h4⟩

theorem earns_order {A B C D U V : X → Bool} (i j : Idx)
    (h1 : Moves i j A C) (h2 : Moves i j B D)
    (h3 : Moves j i A U) (h4 : Moves j i B V)
    (hl : Earns (ind ∘ C) (ind ∘ D)) (hr : Earns (ind ∘ U) (ind ∘ V)) :
    Earns (ind ∘ A) (ind ∘ B) := by
  intro p
  rcases le_total (p i:ℝ) (p j) with hp|hp
  · obtain ⟨q,t,hq,u,v⟩ := hr p
    exact ⟨q,t,hq,(moves_le hp h3).trans u,(moves_le hp h4).trans v⟩
  obtain ⟨q,t,hq,u,v⟩ := hl p
  exact ⟨q,t,hq,(moves_le hp h1).trans u,(moves_le hp h2).trans v⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
