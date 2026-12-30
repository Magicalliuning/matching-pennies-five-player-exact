import TeamEmbed
import NineFloor

namespace OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse
open Bundles.Profile (Backup Incidence)
noncomputable section

variable {n m : ℕ} {p : Die n → I} {S : Finset (Fin n)}

abbrev Links (p : Die n → I) (S : Finset (Fin n)) := ↥(liveIn p S)

structure Labelling (p : Die n → I) (S : Finset (Fin n)) (m : ℕ) where
  v : Fin m → Fin n
  inj : Function.Injective v
  full : S=Finset.univ.image v
  e : Links p S → Die m
  image : ∀ a, (e a).val.image v=a.val.val

theorem labelling_exists (p : Die n → I) (S : Finset (Fin n)) :
    Nonempty (Labelling p S S.card) := by
  classical
  let h : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let v : Fin S.card → Fin n := fun i => (h i).val
  have hin : Function.Injective v := fun _ _ h0 => h.injective (Subtype.ext h0)
  have hfull : S=Finset.univ.image v := by
    ext x
    constructor
    · intro hx
      exact Finset.mem_image.mpr ⟨h.symm ⟨x,hx⟩,Finset.mem_univ _,by simp [v]⟩
    intro hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (h i).property
  have recode (a : Links p S) : ∃ d : Die S.card, d.val.image v=a.val.val := by
    have hs : a.val.val ⊆ S := (Finset.mem_filter.mp a.property).2
    obtain ⟨x,y,hxy,he⟩ := Finset.card_eq_two.mp a.val.property
    have hx := hs (show x∈a.val.val by rw [he];simp)
    have hy := hs (show y∈a.val.val by rw [he];simp)
    rw [hfull] at hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    refine ⟨⟨{i,j},Finset.card_pair (fun e => hxy (congrArg v e))⟩,?_⟩
    rw [he]
    simp
  choose e he using recode
  exact ⟨v,hin,hfull,e,he⟩

namespace Labelling
variable (L : Labelling p S m)

lemma in_set (i : Fin m) : L.v i∈S := by
  have hu : Finset.univ.image L.v⊆S := L.full.ge
  exact hu (Finset.mem_image_of_mem _ (Finset.mem_univ _))

lemma vertex {x : Fin n} (hx : x∈S) : ∃ i,L.v i=x := by
  rw [L.full] at hx
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
  exact ⟨i,hi⟩

lemma incident (a : Links p S) (i : Fin m) : i∈(L.e a).val ↔ L.v i∈a.val.val := by
  rw [←L.image a]
  refine ⟨fun h => Finset.mem_image_of_mem _ h, fun h => ?_⟩
  ·
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
    rwa [← L.inj he]

lemma edges : Function.Injective L.e := by
  intro a b he
  apply Subtype.ext
  apply Subtype.ext
  rw [← L.image a,← L.image b,he]

lemma has_edge {x y : Fin n} (hx : x∈S) (hy : y∈S) (ha : Adj p x y) :
    ∃ a : Links p S, a.val.val={x,y} := by
  obtain ⟨d,hd,hx',hy',hne⟩ := ha
  have eq := die_pair_eq hx' hy' hne
  exact ⟨⟨d,Finset.mem_filter.mpr ⟨hd,by rw [eq];exact Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)⟩⟩,eq⟩

lemma covers (hd : DenseOn p S) :
    BinaryReduction.Sparse.Covers (Finset.univ.image L.e) := by
  intro i
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0<2) (hd _ (L.in_set i)))
  obtain ⟨hys,ha⟩ := mem_adjSet.mp hy
  obtain ⟨a,he⟩ := has_edge (L.in_set i) hys ha
  exact ⟨L.e a,Finset.mem_image_of_mem _ (Finset.mem_univ _),(L.incident a i).mpr (by rw [he];simp)⟩

lemma backup (hd : DenseOn p S) : Backup L.e := by
  intro a i hi
  obtain ⟨j,hij,he⟩ := Bundles.Profile.second (L.e a).property hi
  have h0 : a.val.val={L.v i,L.v j} := by rw [←L.image a,he];simp
  obtain ⟨w,hw,hne⟩ : ∃ w∈adjSet p S (L.v j), w≠L.v i := by
    by_contra! hn
    have hs : adjSet p S (L.v j)⊆{L.v i} := fun k hk => Finset.mem_singleton.mpr (hn k hk)
    have hb := Finset.card_le_card hs
    rw [Finset.card_singleton] at hb
    exact (by decide : ¬2≤1) ((hd _ (L.in_set j)).trans hb)
  obtain ⟨hw,ha⟩ := mem_adjSet.mp hw
  obtain ⟨b,hb⟩ := has_edge (L.in_set j) hw ha
  refine ⟨b,?_,?_⟩
  · intro hab
    have hmem : w∈a.val.val := by rw [hab,hb];simp
    rw [h0] at hmem
    simp [hne,ha.ne.symm] at hmem
  intro k hk hk'
  rw [he,Finset.mem_insert,Finset.mem_singleton] at hk
  rw [hk.resolve_left hk',L.incident,hb]
  simp

lemma reduce (hd : DenseOn p S) (t : Table n) :
    ∃ (q : Die m → I) (u : Table m), Admissible u ∧ live q ⊆ Finset.univ.image L.e ∧
      col p t S true ≤ headPoly q u ∧ col p t S false ≤ tailPoly q u := by
  apply SixEdge.reduce_to_binK p t L.v L.inj L.full _ (L.covers hd)
  intro d hd'
  exact ⟨L.e ⟨d,hd'⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),L.image _⟩

end Labelling
end
end OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
