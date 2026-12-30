import MaskSparse

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
noncomputable section
open BinaryReduction (I)
theorem sparse_sound {H T : ℕ} {P : Proof} (hsparse : sparse P=true) (hc : verify P H T=true) (hf : Monotone (read H)) :
    Earns (ind ∘ read H) (ind ∘ read T) := by
  induction P generalizing H T with
  | wire a b c d e =>
    rw [verify] at hc
    rw [sparse,decide_eq_true_eq] at hsparse
    exact sparse_leaf hc hsparse hf
  | merge i j s l r u v hs hl hr hu hv =>
    simp only [verify,Bool.and_eq_true,bne_iff_ne] at hc
    obtain ⟨⟨⟨⟨⟨hne,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ := hc
    simp only [sparse,Bool.and_eq_true] at hsparse
    obtain ⟨⟨⟨⟨s1,s2⟩,s3⟩,s4⟩,s5⟩ := hsparse
    refine earns_step i j hne (ind_mono.comp hf) ?_ ?_ ?_
    · have hh := hs s1 h1 (by rw [read_same];exact hf.comp (Ordered.same_mono _ _))
      rw [read_same,read_same] at hh
      exact hh
    · intro b
      cases b
      · have hh := hl s2 h2 (by rw [read_pin];exact hf.comp (Ordered.pin_mono _ _))
        rw [read_pin,read_pin] at hh
        exact hh
      have hh := hr s3 h3 (by rw [read_pin];exact hf.comp (Ordered.pin_mono _ _))
      rw [read_pin,read_pin] at hh
      exact hh
    intro b
    cases b
    · have hh := hu s4 h4 (by rw [read_pin];exact hf.comp (Ordered.pin_mono _ _))
      rw [read_pin,read_pin] at hh
      exact hh
    have hh := hv s5 h5 (by rw [read_pin];exact hf.comp (Ordered.pin_mono _ _))
    rw [read_pin,read_pin] at hh
    exact hh
  | order i j a b c d l r hl hr =>
    rw [verify,Bool.and_eq_true] at hc
    rw [sparse,Bool.and_eq_true] at hsparse
    exact earns_order i j (option_moves i j a _) (option_moves i j b _) (option_moves j i c _)
      (option_moves j i d _) (hl hsparse.1 hc.1 (option_mono i j a hf)) (hr hsparse.2 hc.2 (option_mono j i c hf))

def Weak (L : Layout) (r : Tuple) :=
  ∀ (p : Bias Idx) (a : I) (w : ℝ), IsGreatest (groupPairsValues 2) w →
    min ((a:ℝ) * avg p (ind ∘ read (assemble L r.rows true)))
      ((1-(a:ℝ)) * avg p (ind ∘ read (assemble L r.rows false))) ≤ w

def bound_test (L : Layout) (r : Tuple) (P : Proof) :=
  upward (assemble L r.rows true) && sparse P &&
    verify P (assemble L r.rows true) (assemble L r.rows false)

lemma weak {L : Layout} {r : Tuple} {P : Proof} (h : bound_test L r P=true) :
    Weak L r := by
  simp only [bound_test,Bool.and_eq_true] at h
  intro p a w hw
  obtain ⟨q,u,hq,h1,h2⟩ := sparse_sound h.1.2 h.2 (mono_of_upward h.1.1) p
  have he := EightFive.five_binary (t:=u) (k:=1) hq a hw
  rw [pow_one,pow_one] at he
  exact (min_le_min (mul_le_mul_of_nonneg_left h1 a.property.1)
    (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr a.property.2))).trans he

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
