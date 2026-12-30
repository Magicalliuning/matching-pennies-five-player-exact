import NineWitness
import EightFive

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenCore
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
open Information SignedPair HallSparse EightFive
noncomputable section
variable {p u : Bias} {t g : Tab} {w : ℝ} {d : Axis}

theorem shared_nine (hne : ¬IsGreatest (groupPairsValues 2) (value 7))
    (a : I) (ha : value 7≤floorPay u g d.valᶜ 1 a) :
    9≤(StrictPair.shared d u).card := by
  obtain ⟨c,hc,_,_⟩ := threshold_interval
  have hv := (seven_lower hc.1).lt_of_ne (fun h => hne (h ▸ hc))
  have h9 := (five_liveIn_ge_nine (k:=1) u g (by rw [StrictPair.five d])
    (StrictPair.five d) a hc (hv.trans_le ha)).2.2
  have he : liveIn u d.valᶜ=StrictPair.shared d u := by
    ext e
    simp [liveIn,StrictPair.shared,internal,and_comm]
  rwa [he] at h9

def Paired (p : Bias) (t : Tab) : Prop :=
  ∃ d : Axis, Isolated p d ∧ short p=d.val ∧
    (live p).card=(StrictPair.shared d p).card+1 ∧
    9≤(StrictPair.shared d p).card ∧ (StrictPair.shared d p).card≤10 ∧
    ∃ a : I, headPoly p t ≤ floorPay p t d.valᶜ 1 a

def Branch (p : Bias) (t : Tab) :=
  Paired p t ∨ (10≤(live p).card ∧ short p=∅ ∧ SignedPair.terminal p t Finset.univ)

theorem branch (ht : Least p t (value 7) w)
    (hne : ¬IsGreatest (groupPairsValues 2) (value 7)) : Branch p t := by
  rcases NineCore.branch ht hne with ⟨d,hd,hs,hc,_,hl,a,ha⟩|h
  · exact .inl ⟨d,hd,hs,hc,shared_nine hne a (ht.balancedH.ge.trans ha),hl,a,ha⟩
  exact .inr h

theorem ten (ht : Least p t (value 7) w)
    (hne : ¬IsGreatest (groupPairsValues 2) (value 7)) :
    HallFree p Finset.univ ∧ 10≤(live p).card := by
  refine ⟨(NineCore.nine ht hne).1,?_⟩
  rcases branch ht hne with ⟨_,_,_,hc,h9,_⟩|⟨h10,_⟩ <;> omega

theorem paired_shapes (h : Paired p t) :
    ∃ d : Axis, Isolated p d ∧ short p=d.val ∧
      (((live p).card=10 ∧ ∃ e : Axis, internal d.valᶜ \ StrictPair.shared d p={e}) ∨
       ((live p).card=11 ∧ StrictPair.shared d p=internal d.valᶜ)) := by
  obtain ⟨d,hd,hs,hc,h9,h10,_⟩ := h
  refine ⟨d,hd,hs,?_⟩
  have hu : StrictPair.shared d p⊆internal d.valᶜ := Finset.inter_subset_left
  have hn := StrictPair.ten_exact d
  by_cases he : (StrictPair.shared d p).card=10
  · exact .inr ⟨by omega,Finset.eq_of_subset_of_card_le hu (by omega)⟩
  refine .inl ⟨by omega,Finset.card_eq_one.mp ?_⟩
  rw [Finset.card_sdiff_of_subset hu]
  omega

theorem pair_window (ht : Least p t (value 7) w)
    (hne : ¬IsGreatest (groupPairsValues 2) (value 7))
    (a : I) (ha : value 7≤floorPay u g d.valᶜ 1 a) :
    10≤(live p).card ∧ (live p).card≤11 ∧
    9≤(StrictPair.shared d u).card ∧ (StrictPair.shared d u).card≤10 ∧
    (live p).card≤(StrictPair.shared d u).card+1 ∧
    HallFree u d.valᶜ ∧ (∀ i∈d.valᶜ, 2≤(adjSet u d.valᶜ i).card) := by
  obtain ⟨_,h11,_,h10,hr⟩ := SevenEdge5.seven_five_pair_window_eight ht hne a ha
  exact ⟨(ten ht hne).2,h11,shared_nine hne a ha,h10,hr⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenCore
