import MaskSuccessors

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
open OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Quotient (Admits Refines Same score)
open Profile (Rows twist turn)
noncomputable section
set_option exponentiation.threshold 1100

def state (L : Layout) (R : Rows) (hL : ∀ i j,L.live (L.pos i j)=true) : Quotient.State Idx where
  active := Finset.univ.filter fun i => L.live i=true
  wins b x := read (assemble L R b) x
  reads b x y h := by
    have hu (i : Fin 5) : x ∘ L.pos i=y ∘ L.pos i := by
      funext j
      exact h _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hL i j⟩)
    apply Bool.eq_iff_iff.mpr
    rw [assembly,assembly]
    simp only [hu]

variable {L K : Layout} {R U : Rows}

def Supports (L : Layout) (R : Rows) (i j : Idx) : Bool → Bundles.Kernel Idx :=
  fun b => ind ∘ read (same i j (assemble L R b))

def Can (L : Layout) (R : Rows) :=
  ∃ i j, L.live i=true ∧ L.live j=true ∧ i≠j ∧
    ∀ p : Bias Idx, ∃ (q : Bias (Die 5)) (t : BinaryReduction.Table 5), ∀ b,
      avg p (Supports L R i j b) ≤ SignedPair.col q t Finset.univ b

lemma can_of_escape {r : Tuple} (h : Escape L r) : Can L r.rows := by
  obtain ⟨i,j,P,hp⟩ := h
  simp only [works,Bool.and_eq_true] at hp
  have ht := Sample.correct _ hp.2
  obtain ⟨⟨hi,hj⟩,hk⟩ := hp
  have hn : i≠j := by
    simp only [Sample.ok,Bool.and_eq_true,bne_iff_ne,result] at hk
    exact hk.1.1
  refine ⟨i,j,hi,hj,hn,fun p => ?_⟩
  obtain ⟨q,t,h1,h2⟩ := Ordered.run ht p
  refine ⟨q,t,fun b => ?_⟩
  cases b
  · exact h2
  exact h1

def Present (L : Layout) := ∀ i j, L.live (L.pos i j)=true

lemma present9 : Present nine := by unfold Present;decide
lemma present10 : Present ten := by unfold Present;decide

theorem can_iff (hs : Present L) :
    Can L R ↔ ∃ i j, ∃ hi : i∈(state L R hs).active, j∈(state L R hs).active ∧
        ∃ hn : i≠j, Admits (Quotient.glue (state L R hs) i j hi hn) 5 := by
  constructor
  · rintro ⟨i,j,hi,hj,hne,h⟩
    refine ⟨i,j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,hne,fun p => ?_⟩
    obtain ⟨q,t,hq⟩ := h p
    refine ⟨q,t,fun b => ?_⟩
    have hh := hq b
    rw [Supports,read_same] at hh
    exact hh
  rintro ⟨i,j,hi,hj,hn,h⟩
  refine ⟨i,j,(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2,hn,fun p => ?_⟩
  obtain ⟨q,t,hq⟩ := h p
  refine ⟨q,t,fun b => ?_⟩
  rw [Supports,read_same]
  exact hq b

theorem reuse {s : Present L} {h : Present K} {σ : Equiv.Perm Idx} {c : Bool}
    (hr : Refines σ c (state L R s) (state K U h)) (hu : Can K U) :
    Can L R := by
  obtain ⟨i,j,hi,hj,hn,ha⟩ := (can_iff h).mp hu
  exact (can_iff s).mpr ⟨σ i,σ j,hr.1 _ hi,hr.1 _ hj,σ.injective.ne hn,
    Quotient.transfer (Quotient.glue_refines hr hi hn) ha⟩

theorem equivalent {s : Present L} {h : Present K} {σ : Equiv.Perm Idx} {c : Bool}
    (hr : Same σ c (state L R s) (state K U h)) : Can L R ↔ Can K U :=
  ⟨reuse (Quotient.first (Quotient.back hr)),reuse (Quotient.first hr)⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
