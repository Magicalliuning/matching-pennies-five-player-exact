import OrderedPair
import Rewire
import ShiftLaw

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Ordered
open BinaryReduction (I Table)
open SignedPair (col)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F G : Kernel ι} {n : ℕ} {S : Finset (Fin n)}

/-- Certificates use only inequalities on individual scores, input
assignments and realisations of both possible bias orders. -/
inductive Tree (n : ℕ) (S : Finset (Fin n)) : Kernel ι → Kernel ι → Prop
  | leaf {F G : Kernel ι} (e : ι → Die n) (he : Resolves e S F G)
      (hF : ∀ x,F x≤1) (hG : ∀ x,G x≤1) : Tree n S F G
  | step {F G : Kernel ι} (i j : ι) (h : i≠j) (hf : Monotone F)
      (same : Tree n S (F ∘ equal i j) (G ∘ equal i j))
      (left : ∀ b, Tree n S (F ∘ setBit i b) (G ∘ setBit i b))
      (right : ∀ b, Tree n S (F ∘ setBit j b) (G ∘ setBit j b)) :
      Tree n S F G
  | order {A B C D U V : Roll ι → Bool} (i j : ι)
      (h1 : Moves i j A C) (h2 : Moves i j B D)
      (h3 : Moves j i A U) (h4 : Moves j i B V)
      (first : Tree n S (ind ∘ C) (ind ∘ D)) (second : Tree n S (ind ∘ U) (ind ∘ V)) :
      Tree n S (ind ∘ A) (ind ∘ B)

theorem run (h : Tree n S F G) (p : Bias ι) :
    ∃ (q : Bias (Die n)) (t : Table n), avg p F≤col q t S true ∧ avg p G≤col q t S false := by
  induction h generalizing p with
  | leaf e he hF hG =>
    obtain ⟨q,t,_,h1,h2⟩ := rewire p he hF hG
    exact ⟨q,t,h1,h2⟩
  | @step F G i j h hf _ _ _ ih il ir =>
    rcases pair p h hf G with ⟨a,h1,h2⟩|⟨a,b,h1,h2⟩|⟨a,b,h1,h2⟩
    · obtain ⟨q,t,u,v⟩ := ih (Function.update p i a)
      exact ⟨q,t,h1.trans u,h2.trans v⟩
    · obtain ⟨q,t,u,v⟩ := ir b (Function.update p i a)
      exact ⟨q,t,h1.trans u,h2.trans v⟩
    obtain ⟨q,t,u,v⟩ := il b (Function.update p j a)
    exact ⟨q,t,h1.trans u,h2.trans v⟩
  | order i j h1 h2 h3 h4 _ _ il ir =>
    rcases le_total (p i:ℝ) (p j) with hp|hp
    · obtain ⟨q,t,u,v⟩ := ir p
      exact ⟨q,t,(moves_le hp h3).trans u,(moves_le hp h4).trans v⟩
    obtain ⟨q,t,u,v⟩ := il p
    exact ⟨q,t,(moves_le hp h1).trans u,(moves_le hp h2).trans v⟩

theorem realize {k : ℕ} (h : Tree n S F G) (p : Bias ι) (a : I) (hk : n=S.card+2*k) :
    ∃ f : Profile n, (∀ i, Measurable (f i)) ∧
      (a:ℝ)^k * avg p F ≤ probAllHeads f ∧ (1-(a:ℝ))^k * avg p G ≤ probAllTails f := by
  obtain ⟨q,t,h1,h2⟩ := run h p
  obtain ⟨f,hf,hh,ht⟩ := SignedPair.realize q t a k hk
  exact ⟨f,hf,(mul_le_mul_of_nonneg_left h1 (pow_nonneg a.property.1 k)).trans_eq hh.symm,
    (mul_le_mul_of_nonneg_left h2 (pow_nonneg (sub_nonneg.mpr a.property.2) k)).trans_eq ht.symm⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Ordered
