import MaskTree

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
set_option exponentiation.threshold 1100
structure Sample where
  H : ℕ
  T : ℕ
  i : Idx
  j : Idx
  cert : Proof

def Sample.ok (s : Sample) :=
    s.i != s.j && upward s.H && verify s.cert (same s.i s.j s.H) (same s.i s.j s.T)

noncomputable def Sample.count (s : Sample) (b : Bool) :=
  ind ∘ read (same s.i s.j (if b then s.H else s.T))

lemma Sample.correct (s : Sample) (h : s.ok=true) :
    Ordered.Tree 5 Finset.univ (s.count true) (s.count false) := by
  simp only [Sample.ok,Bool.and_eq_true] at h
  exact sound h.2 (by rw [read_same];exact (mono_of_upward h.1.2).comp (Ordered.same_mono _ _))
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
