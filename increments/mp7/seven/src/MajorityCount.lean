import MajorityResult
import ColourCount
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Majority
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section
variable {p : Bias} {t : Tab} {i : Player} {w j : ℝ}

def extreme (p : Bias) := (live p).filter fun d => (p d:ℝ)<1/3 ∨ 2/3<(p d:ℝ)

def AllFree (p : Bias) (t : Tab) := ∀ d∈live p, Free p t d

lemma local_degree (H : Least p t (value 7) w) (U : AllFree p t)
    (C : ColorTips p t) (i : Player) :
    4≤(ports p i).card+((extreme p).filter (fun d => i∈d.val)).card := by
  obtain ⟨j,hj⟩ := neighbor H i
  have h0 := Finset.card_pos.mpr (show (ports p i).Nonempty from ⟨_,hj.ports⟩)
  by_cases h1 : (ports p i).card=1
  · have he : {spoke i j}=ports p i := Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr hj.ports) (by rw [h1,Finset.card_singleton])
    have hd : Decodes t p (spoke i j) := H.leaf (i:=i) (fun e he' hi =>
      Finset.mem_singleton.mp (he.symm ▸ (show e∈ports p i from Finset.mem_filter.mpr ⟨he',hi⟩)))
    exact ((U _ hj.2).2 true (hd true)).elim
  by_cases h2 : (ports p i).card=2
  · obtain ⟨k,hk,hne,hT⟩ := second_neighbor hj h2
    let r : Triangle := ⟨j,k,i,hne,hk.1.symm,hj.1⟩
    obtain ⟨_,b,hf,_⟩ := C r hT hj.2 hk.flip.2
    exact ((U _ hj.2).2 b hf).elim
  by_cases h3 : (ports p i).card=3
  · obtain ⟨d,hd,hu⟩ := off_mid H h3 (fun d hd => U d (Finset.mem_filter.mp hd).1)
    have hp : d∈(extreme p).filter (fun d => i∈d.val) := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1,hu⟩,(Finset.mem_filter.mp hd).2⟩
    have := Finset.card_pos.mpr ⟨_,hp⟩
    omega
  omega

theorem size (H : Least p t (value 7) w) (U : AllFree p t) (C : ColorTips p t) :
    14≤(live p).card+(extreme p).card := by
  have he := Finset.sum_le_sum (s:=Finset.univ) fun i _ => local_degree H U C i
  rw [Finset.sum_add_distrib,count_ports,Finset.sum_const] at he
  have hu := count_ports (prior (extreme p))
  unfold ports at hu
  rw [prior_live] at hu
  rw [hu] at he
  change 28≤_ at he
  omega

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Majority

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel MeasureTheory
noncomputable section
variable {p : Bias} {t : Tab} {j w : ℝ}

def Screen (p : Bias) (t : Tab) (w : ℝ) :=
  Filtered p t w ∧
  (SquareCount.forcedOnce p t true).card+(SquareCount.forcedOnce p t false).card ≤ 10 ∧
  (∀ i, (ports p i).card=3 → Majority.Unforced p t i →
    ∃ d∈ports p i, (p d:ℝ)<1/3 ∨ 2/3<(p d:ℝ)) ∧
  (Majority.AllFree p t → 14≤(live p).card+(Majority.extreme p).card)

def ScreenCounter (j : ℝ) := ∃ (p : Bias) (g : Choices) (w : ℝ),
    Screen p (table g) w ∧ headScore 2 j (pairBias j)<headPoly p (table g)

theorem screened (h : Least p t (value 7) w) (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j)
    (hv : headScore 2 j (pairBias j)<value 7) : Screen p t w := by
  have H := of_least h hj he hv
  exact ⟨⟨H,fun b => ⟨SquareCount.thin h b,SquareCount.forced_card h b⟩⟩,
    SquareCount.total_once h,fun _ => Majority.off_mid h,fun hu => Majority.size h hu H.colours⟩

theorem screen_iff (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    ScreenCounter j ↔ ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧
      headScore 2 j (pairBias j)<min (probAllHeads f) (probAllTails f) := by
  constructor
  · rintro ⟨p,g,w,hN,hg⟩
    exact lift ⟨p,g,w,hN.1.1,hg⟩
  rintro ⟨f,hf,hh⟩
  have hv : headScore 2 j (pairBias j)<value 7 :=
    hh.trans_le (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩)
  obtain ⟨p,t,w,H⟩ := least_exists
  obtain ⟨g,hg⟩ := decode H.admissible
  exact ⟨p,g,w,by rw [hg];exact screened H hj he hv,by rwa [hg,H.balancedH]⟩

theorem seven_screen_iff :
    IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
      ¬∃ j ∈ Set.Ioo (0:ℝ) 1, rootEq j ∧ ScreenCounter j := by
  rw [seven_iff_no_witness]
  apply not_congr
  constructor
  · rintro ⟨j,hj,he,hc⟩
    exact ⟨j,hj,he,(screen_iff hj he).mpr (lift hc)⟩
  rintro ⟨j,hj,he,hc⟩
  exact ⟨j,hj,he,(counter_iff hj he).mpr ((screen_iff hj he).mp hc)⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
