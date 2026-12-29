import TipInterval
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TipPair
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel Opposition
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool} {w : ℝ}

theorem interval (H : Live p t r b) (ht : Least p t (value 7) w) :
    let x := prob (p r.d) b
    let y := prob (p r.f) b
    319/1000<x ∧ 319/1000<y ∧ 209/1000<x*y ∧ x*y<821/1000 ∧
      (x*y≤31/100 → x<431/500 ∧ y<431/500) := by
  obtain ⟨q,hq,hd,hf⟩ := H.flip
  have h1 := from_game H ht
  have h2 := from_game hq ht
  rw [hd,hf] at h2
  have hx := prob_live H.ld b
  have hy := prob_live H.lf b
  refine ⟨single hx hy h1,single hy hx h2,?_,?_,fun hu =>
    ⟨small_product hy hx h2 (by rwa [mul_comm]),small_product hx hy h1 hu⟩⟩
  · rcases le_total (prob (p r.d) b) (prob (p r.f) b) with h|h
    · exact (product_bounds hx hy h h1).1
    rw [mul_comm];exact (product_bounds hy hx h h2).1
  rcases le_total (prob (p r.d) b) (prob (p r.f) b) with h|h
  · exact (product_bounds hx hy h h1).2
  rw [mul_comm];exact (product_bounds hy hx h h2).2

lemma star_pay (H : Live p t r b) (ht : Least p t (value 7) w)
    (hu : frac r p b≤31/100) (c : Bool) :
    (value 7/5000)^4*avg p (Channel.R r t b c)≤v r t p b c := by
  have hv : 0<value 7 := lt_trans (by norm_num [Vlo]) lower_numeric
  have ha (j : Player) (hj : j∈r.teamᶜ) : Arm r j (spoke r.j j) :=
    ⟨hj,by
      have hh : r.j≠j := by rintro rfl; simp [Triangle.team] at hj
      simp [spoke,hh]⟩
  have hc : r.teamᶜ.card=4 := by rw [Finset.card_compl,r.team_card];rfl
  rw [←hc]
  exact Clash.all_inputs ht _ (by simp [Triangle.team])
    ⟨by positivity,by linarith only [hv]⟩ (fun j hj hd => (Clash.pin_floor H ht hu (ha j hj) hd).le)
    (fun z => ((mode r ht.admissible b c).gy.range z).1)
    ((mode r ht.admissible b c).right.weaken (fun d hd => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hd).2.1⟩))

def Bounds (p : Bias) (t : Tab) :=
  ∀ (r : Triangle) (b : Bool), Live p t r b →
    let x := prob (p r.d) b
    let y := prob (p r.f) b
    base<57/20*score x y ∧ 319/1000<x ∧ 319/1000<y ∧
      209/1000<x*y ∧ x*y<821/1000 ∧ (x*y≤31/100 → x<431/500 ∧ y<431/500) ∧
      (x*y≤31/100 → ∀ c, (headPoly p t/5000)^4*avg p (Channel.R r t b c)≤v r t p b c)

theorem bounds (ht : Least p t (value 7) w) : Bounds p t := by
  intro r b H
  obtain ⟨h1,h2,h3,h4,h5⟩ := interval H ht
  rw [ht.balancedH]
  exact ⟨from_game H ht,h1,h2,h3,h4,h5,fun hu c => star_pay H ht hu c⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TipPair

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel MeasureTheory
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ}

def PairCounter (j : ℝ) :=
  ∃ (p : Bias) (g : Choices) (w : ℝ), Screen p (table g) w ∧
    Pool.AllCuts p (table g) (headPoly p (table g)) ∧ ArmConditions p (table g) ∧ Clash.Guards p (table g) ∧
    TipPair.Bounds p (table g) ∧
    headScore 2 j (pairBias j)<headPoly p (table g)

theorem pair_iff {j : ℝ} (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    PairCounter j ↔ ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧
      headScore 2 j (pairBias j)<min (probAllHeads f) (probAllTails f) := by
  constructor
  · rintro ⟨p,g,w,hn,_,_,_,_,hg⟩
    exact lift ⟨p,g,w,hn.1.1,hg⟩
  rintro ⟨f,hf,hh⟩
  have hv : headScore 2 j (pairBias j)<value 7 :=
    hh.trans_le (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩)
  obtain ⟨p,t,w,H⟩ := least_exists
  obtain ⟨g,hg⟩ := decode H.admissible
  have h0 : 0<value 7 := lt_trans (by norm_num [Vlo]) lower_numeric
  refine ⟨p,g,w,?_⟩
  rw [hg,H.balancedH]
  exact ⟨screened H hj he hv,(Pool.allCuts_iff h0).mpr (Pool.necessary p t),arms H,Clash.guards H,TipPair.bounds H,hv⟩

theorem seven_pair_iff :
    IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
      ¬∃ j ∈ Set.Ioo (0:ℝ) 1, rootEq j ∧ PairCounter j := by
  rw [seven_pin_iff]
  apply not_congr
  constructor
  · rintro ⟨j,hj,he,hc⟩
    exact ⟨j,hj,he,(pair_iff hj he).mpr ((pin_iff hj he).mp hc)⟩
  rintro ⟨j,hj,he,hc⟩
  exact ⟨j,hj,he,(pin_iff hj he).mpr ((pair_iff hj he).mp hc)⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
