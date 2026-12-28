import TwoHighBound
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TwoHigh
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {r : Triangle} {t : Tab} {b : Bool} {F G : Kernel}
  {s x y z m n v' h k l D K M w : ℝ}

theorem exact_bound (h : Live p t r b) (ht : Least p t (value 7) w)
    (hc : Saturated r t p b)
    {j : ℝ} (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    value 7 ≤ headScore 2 j (pairBias j) := by
  rcases le_total (prob (p r.d) b) (prob (p r.f) b) with ho|ho
  · exact saturated_bound h ht hc ho hj he
  obtain ⟨q,hq,hi,hj',_,hd,hf,hee,hs⟩ := Opposition.flip h
  apply saturated_bound hq ht _ (by rw [hd,hf];exact ho) hj he
  unfold Saturated u v Channel.L Channel.R Solo.leaf Solo.fix
  rw [hi,hj',hee,hs]
  exact ⟨hc.2,hc.1⟩

theorem degree (h : Live p t r b) (ht : Least p t (value 7) w)
    (hi : (ports p r.i).card≤3) (hj : (ports p r.j).card≤3)
    {k : ℝ} (hk : k∈Set.Ioo (0:ℝ) 1) (he : rootEq k) :
    value 7 ≤ headScore 2 k (pairBias k) :=
  exact_bound h ht ⟨Opposition.high_left h ht hi,Opposition.high_right h ht hj⟩ hk he

theorem neighbor (h : Live p t r b) (ht : Least p t (value 7) w)
    {k : ℝ} (hk : k∈Set.Ioo (0:ℝ) 1) (he : rootEq k)
    (hv : headScore 2 k (pairBias k)<value 7) :
    (4≤(ports p r.j).card ∧ v r t p b b < back t p b r.teamᶜ) ∨
    (4≤(ports p r.i).card ∧ u r t p b b < back t p b r.teamᶜ) := by
  obtain ⟨h1,h2⟩ := u_less r ht.admissible p b b
  rcases h1.eq_or_lt with h1|h1
  · rcases h2.eq_or_lt with h2|h2
    · exact (hv.not_ge (exact_bound h ht ⟨h1,h2⟩ hk he)).elim
    left
    refine ⟨?_,h2⟩
    by_contra! hn
    exact h2.ne (Opposition.high_right h ht (by omega))
  right
  refine ⟨?_,h1⟩
  by_contra! hn
  exact h1.ne (Opposition.high_left h ht (by omega))


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TwoHigh
