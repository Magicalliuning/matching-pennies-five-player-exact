import Stationary

/-! Simultaneous first-order optimality for all active dice. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction.Optimality
open Rigidity
variable {n : ℕ}
noncomputable section


/-- The search predicate uses a single weight on all axes, including both endpoints. -/
def StationaryAt (p : Die n → I) (t : Table n) (v : ℝ) : Prop :=
  Admissible t ∧ (live p).Nonempty ∧ headPoly p t = v ∧ tailPoly p t = v ∧
  (∀ d ∈ live p, ∀ b : Bool,
    min (headPoly (pin p d b) t) (tailPoly (pin p d b) t) < v) ∧
  ∃ w ∈ Set.Ioo (0:ℝ) 1, ∀ d ∈ live p, ∀ b : Bool,
    linear (headPoly (pin p d b) t) (tailPoly (pin p d b) t) w = v

lemma reduce_axes (p : Die n → I) (f g : Outcome n → ℝ) (v : ℝ)
    (h : v ≤ min (avg p f) (avg p g)) :
    ∃ q : Die n → I, v ≤ min (avg q f) (avg q g) ∧
      ∀ d ∈ live q, ∀ b : Bool, min (avg (pin q d b) f) (avg (pin q d b) g) < v := by
  by_cases hz : ∀ d ∈ live p, ∀ b : Bool, min (avg (pin p d b) f) (avg (pin p d b) g) < v
  · exact ⟨p,h,hz⟩
  · push Not at hz
    obtain ⟨d,hd,b,hb⟩ := hz
    exact reduce_axes (pin p d b) f g v hb
termination_by (live p).card
decreasing_by exact pin_live hd _

theorem stationary_max (hn : 2 ≤ n) (hv : 0 < value n) :
    ∃ (q : Die n → I) (t : Table n), StationaryAt q t (value n) := by
  obtain ⟨⟨p,t⟩,ht,he⟩ := (monotone_max hn).1
  change Admissible t at ht
  let f : Outcome n → ℝ := fun z => ∏ i, (t i (fun d => z d.1) : ℝ)
  let g : Outcome n → ℝ := fun z => ∏ i, (1 - (t i (fun d => z d.1) : ℝ))
  have hm (q : Die n → I) : min (avg q f) (avg q g) ≤ value n :=
    (value_attained n).2 ⟨(q,t),rfl⟩
  have hh : value n ≤ min (avg p f) (avg p g) := he.ge
  obtain ⟨q,hq,hpin⟩ := reduce_axes p f g (value n) hh
  have hl : (live q).Nonempty := by
    by_contra hn'
    obtain ⟨z,hz⟩ := pure_law (Finset.not_nonempty_iff_eq_empty.mp hn')
    rw [hz f,hz g] at hq
    obtain ⟨hf,hg⟩ := lt_min_iff.mp (hv.trans_le hq)
    let i : Fin n := ⟨0,by omega⟩
    rcases ht.2 i (fun d => z d.1) with h|h
    · exact hf.ne' (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h]; simp))
    · exact hg.ne' (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h]; simp))
  obtain ⟨hF,hG,hwt⟩ := active_weight q f g (value n) hm hq hl hpin
  exact ⟨q,t,ht,hl,hF,hG,hpin,hwt⟩

theorem stationary_iff {r : ℝ} (hn : Odd n) (h5 : 5 ≤ n)
    (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hb : headScore ((n-3)/2) r (pairBias r) = tailScore ((n-3)/2) r (pairBias r)) :
    IsGreatest (groupPairsValues ((n-3)/2)) (value n) ↔
      ∀ (p : Die n → I) (t : Table n) (v : ℝ), StationaryAt p t v →
        v ≤ headScore ((n-3)/2) r (pairBias r) := by
  rw [monotone_iff hn h5 hr hb]
  constructor
  · intro hu p t v hc
    have hh := hu p t hc.1
    rwa [hc.2.2.1,hc.2.2.2.1,min_self] at hh
  · intro hu p t _
    have hle : min (headPoly p t) (tailPoly p t) ≤ value n :=
      (value_attained n).2 ⟨(p,t),rfl⟩
    by_contra! hlt
    have hm : 0 < headScore ((n-3)/2) r (pairBias r) :=
      mul_pos (pow_pos hr.1 _) (pow_pos (bias_range hr).1 _)
    obtain ⟨q,u,hq⟩ := stationary_max (by omega : 2 ≤ n) (hm.trans (hlt.trans_le hle))
    exact (not_lt.mpr (hu q u (value n) hq)) (hlt.trans_le hle)

#print axioms stationary_max
#print axioms stationary_iff

end
end OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction.Optimality
