import RowCriterion

/-! On five vertices choose two missing links. Their intersection determines
a relabelling into one of the two fixed layouts. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
open BinaryReduction (I)
open HallSparse
variable {n : ℕ} {S : Finset (Fin n)} {p : Die n → I}

def Fits (p : Die n → I) (S : Finset (Fin n)) (L : Layout) :=
  ∃ v : Fin 5 → Fin n, Function.Injective v ∧ S = Finset.univ.image v ∧
    ∀ d∈liveIn p S, ∃ j, (L.edge j).val.image v = d.val

def Omit (L : Layout) (u w : Fin 5) :=
  ∀ i j : Fin 5, i≠j → ({i,j} : Finset (Fin 5))={0,1} ∨
    ({i,j} : Finset (Fin 5))={u,w} ∨ ∃ k, (L.edge k).val={i,j}

lemma path_omit : Omit path 0 2 := by unfold Omit;decide
lemma matching_omit : Omit matching 2 3 := by unfold Omit;decide

lemma path_inj : Function.Injective path.edge := by
  change ∀ ⦃i j⦄, path.edge i=path.edge j → i=j
  decide

lemma matching_inj : Function.Injective matching.edge := by
  change ∀ ⦃i j⦄, matching.edge i=matching.edge j → i=j
  decide

lemma inj_five {v : Fin 5 → Fin n} (hs : S.card=5) (h : S=Finset.univ.image v) :
    Function.Injective v := by
  have he : (Finset.univ.image v).card=(Finset.univ : Finset (Fin 5)).card := by
    rw [←h,hs];simp
  exact fun i j h0 => Finset.card_image_iff.mp he (Finset.mem_univ i) (Finset.mem_univ j) h0

theorem fits_of_omit {L : Layout} {a b : Fin 5} (ho : Omit L a b)
    (hs : S.card=5) (v : Fin 5 → Fin n) (h : S=Finset.univ.image v)
    (h1 : ({v 0,v 1} : Finset (Fin n))∉(liveIn p S).image Subtype.val)
    (h2 : ({v a,v b} : Finset (Fin n))∉(liveIn p S).image Subtype.val) : Fits p S L := by
  refine ⟨v,inj_five hs h,h,?_⟩
  intro d hd
  have ht := (Finset.mem_filter.mp hd).2
  obtain ⟨x,y,hxy,he⟩ := Finset.card_eq_two.mp d.property
  have hx : x ∈ S := ht (by rw [he];simp)
  have hy : y ∈ S := ht (by rw [he];simp)
  rw [h] at hx hy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  have hdv : ({i,j} : Finset (Fin 5)).image v∈(liveIn p S).image Subtype.val := by
    simpa only [Finset.image_insert,Finset.image_singleton,←he] using
      (show d.val∈(liveIn p S).image Subtype.val from Finset.mem_image_of_mem _ hd)
  rcases ho i j (fun e => hxy (congrArg v e)) with h0|h0|⟨k,hk⟩
  · rw [h0,Finset.image_insert,Finset.image_singleton] at hdv
    exact (h1 hdv).elim
  · rw [h0,Finset.image_insert,Finset.image_singleton] at hdv
    exact (h2 hdv).elim
  exact ⟨k,by rw [hk,Finset.image_insert,Finset.image_singleton,he]⟩

lemma second {A : Finset (Fin n)} (ha : A.card=2) {i : Fin n} (hi : i∈A) :
    ∃ j, i≠j ∧ A={i,j} := by
  obtain ⟨a,b,hab,h⟩ := Finset.card_eq_two.mp ha
  rw [h] at hi
  rcases Finset.mem_insert.mp hi with he|he
  · subst i
    exact ⟨_,hab,h⟩
  rw [Finset.mem_singleton] at he
  subst i
  exact ⟨_,hab.symm,h.trans (Finset.pair_comm _ _)⟩

lemma disjoint_case (hs : S.card=5) {A B : Finset (Fin n)}
    (ha : A⊆S) (hb : B⊆S) (hA : A.card=2) (hB : B.card=2) (hd : Disjoint A B)
    (hx : A∉(liveIn p S).image Subtype.val) (hy : B∉(liveIn p S).image Subtype.val) :
    Fits p S matching := by
  have hu : A∪B ⊆ S := Finset.union_subset ha hb
  have hc : (S \ (A∪B)).card=1 := by
    rw [Finset.card_sdiff_of_subset hu,Finset.card_union_of_disjoint hd,hA,hB,hs]
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp hc
  have eq := (Finset.union_sdiff_of_subset hu).symm
  rw [hr] at eq
  obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp hA
  obtain ⟨c,d,_,rfl⟩ := Finset.card_eq_two.mp hB
  refine fits_of_omit matching_omit hs ![a,b,c,d,r] ?_ hx hy
  rw [show (Finset.univ : Finset (Fin 5))={0,1,2,3,4} by decide]
  rw [eq]
  ext z
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.image_insert,
    Finset.image_singleton]
  simp
  tauto

lemma adjacent_case (hs : S.card=5) {A B : Finset (Fin n)}
    (ha : A⊆S) (hb : B⊆S) (hA : A.card=2) (hB : B.card=2) (hne : A≠B)
    (hd : ¬Disjoint A B)
    (hx : A∉(liveIn p S).image Subtype.val) (hy : B∉(liveIn p S).image Subtype.val) :
    Fits p S path := by
  obtain ⟨i,hi,hj⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨j,hij,rfl⟩ := second hA hi
  obtain ⟨k,hik,rfl⟩ := second hB hj
  have hjk : j≠k := fun h => hne (by rw [h])
  have hu : ({i,j,k} : Finset (Fin n))⊆S := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff] at ha hb ⊢
    exact ⟨ha.1,ha.2,hb.2⟩
  have hc : (S \ {i,j,k}).card=2 := by
    rw [Finset.card_sdiff_of_subset hu,hs,Finset.card_insert_of_notMem (by simp [hij,hik]),
      Finset.card_pair hjk]
  obtain ⟨a,b,_,hab⟩ := Finset.card_eq_two.mp hc
  have eq := (Finset.union_sdiff_of_subset hu).symm
  rw [hab] at eq
  refine fits_of_omit path_omit hs ![i,j,k,a,b] ?_ hx hy
  rw [show (Finset.univ : Finset (Fin 5))={0,1,2,3,4} by decide]
  rw [eq]
  ext z
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.image_insert,
    Finset.image_singleton]
  simp
  tauto

theorem classify (hs : S.card=5) (he : (liveIn p S).card≤8) :
    Fits p S path ∨ Fits p S matching := by
  let E : Finset (Finset (Fin n)) := (liveIn p S).image Subtype.val
  have hu : E⊆S.powersetCard 2 := by
    intro A h
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hd).2,d.property⟩
  have h2 : 1 < (S.powersetCard 2 \ E).card := by
    rw [Finset.card_sdiff_of_subset hu,Finset.card_powersetCard,hs]
    have hc : E.card≤8 := Finset.card_image_le.trans he
    change 1 < 10-E.card
    omega
  obtain ⟨A,hA,B,hB,hne⟩ := Finset.one_lt_card.mp h2
  obtain ⟨ha,hx⟩ := Finset.mem_sdiff.mp hA
  obtain ⟨hb,hy⟩ := Finset.mem_sdiff.mp hB
  obtain ⟨ha,ca⟩ := Finset.mem_powersetCard.mp ha
  obtain ⟨hb,cb⟩ := Finset.mem_powersetCard.mp hb
  by_cases hd : Disjoint A B
  · exact .inr (disjoint_case hs ha hb ca cb hd hx hy)
  exact .inl (adjacent_case hs ha hb ca cb hne hd hx hy)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
