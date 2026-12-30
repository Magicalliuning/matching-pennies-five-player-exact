import ChainType
import FiveBridge

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Chain
open BinaryReduction (I Table Admissible headPoly tailPoly)
open BinaryReduction.Rigidity (live)
open SignedPair (col)
open Profile
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
  {F G : Kernel ι} {e : ι → Die n} {d : Die n} {i j : Fin n}

theorem omit_input (p : Bias ι) (h : Each e (Pos F) (Pos G)) (hb : Backup e)
    (hf : ∀ x,F x≤1) (hg : ∀ x,G x≤1)
    {u : Fin 2 → ι} (hi : Incidence e i u) (hn : ¬Tight (Pos F) (Pos G) u) :
    ∃ (q : Bias (Die n)) (t : Table n), (live q).card < Fintype.card ι ∧
      avg p F≤col q t Finset.univ true ∧ avg p G≤col q t Finset.univ false := by
  obtain ⟨a,b,hab,hr⟩ := change_link hb h hi hn
  obtain ⟨q,t,hq,h1,h2⟩ := rewire p (resolved hr) hf hg
  refine ⟨q,t,(Finset.card_le_card hq).trans_lt ?_,h1,h2⟩
  rw [←Finset.card_univ]
  refine Finset.card_image_le.lt_of_ne fun he => ?_
  exact hab (Finset.card_image_iff.mp he (Finset.mem_univ a) (Finset.mem_univ b)
    (by simp [hab.symm]))

theorem path (s : Three ι) (p : Bias ι) (h : Each e (Pos F) (Pos G)) (hb : Backup e)
    (hf : ∀ x,F x≤1) (hg : ∀ x,G x≤1)
    (hi : Incidence e i ![s.l,s.m]) (hj : Incidence e j ![s.r,s.m])
    (hd : Linkable s e Finset.univ d) :
    ∃ (q : Bias (Die n)) (t : Table n), (live q).card < Fintype.card ι ∧
      avg p F≤col q t Finset.univ true ∧ avg p G≤col q t Finset.univ false := by
  by_cases ht : Tight (Pos F) (Pos G) ![s.l,s.m]
  · by_cases hu : Tight (Pos F) (Pos G) ![s.r,s.m]
    · rcases types s h hi hj ht hu with hr|hr
      · exact compress s true p hd (resolved h) hf hg (.inl hr)
      exact compress s false p hd (resolved h) hf hg (.inr hr)
    exact omit_input p h hb hf hg hj hu
  exact omit_input p h hb hf hg hi ht

theorem binary (s : Three ι) {p : Bias (Die n)} {u : Table n} (ht : Admissible u)
    (he : Function.Injective e) (hp : live p ⊆ Finset.univ.image e) (hb : Backup e)
    (hi : Incidence e i ![s.l,s.m]) (hj : Incidence e j ![s.r,s.m])
    (hd : Linkable s e Finset.univ d) :
    ∃ (q : Bias (Die n)) (t : Table n), (live q).card < Fintype.card ι ∧
      headPoly p u ≤ headPoly q t ∧ tailPoly p u ≤ tailPoly q t := by
  obtain ⟨q,t,hq,h1,h2⟩ := path s (p ∘ e) (directed_projection ht hp) hb
    (fun x => (proj_range _ _ _ _ x).2) (fun x => (proj_range _ _ _ _ x).2) hi hj hd
  exact ⟨q,t,hq,(projected_le he p u true).trans h1,(projected_le he p u false).trans h2⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Chain
