import PetalResult
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {p : Bias} {t : Tab} {i : Player} {S : Team} {g : Kernel}
  {b : Bool} {s h w : ℝ} {r : Triangle} {a : Axis}

theorem Data.spoke (H : Data p t i S b g s h) : s ≤ 2/3 := by
  have hp : 0 < h := by
    rcases H.h_unit.1.eq_or_lt with he|he
    · have ht := H.front
      rw [←he,zero_mul,zero_mul] at ht
      exact ((lt_trans (by norm_num [Vlo] : 0<Vlo) lower_numeric).ne' ht).elim
    exact he
  by_contra! hn
  obtain ⟨c,hc,hf⟩ := fit_law ⟨hn,H.s_open.2⟩ ⟨hp,H.h_unit.2⟩ H.pos_gain (Soft.avg_unit p H.unit)
  have hv := H.close hc hf
  exact (lt_trans (by norm_num [target] : target<6191442904430897288/(10:ℝ)^19)
    necessary_product).not_ge hv

theorem spoke_bound (hw : Wing p r a) (ht : Least p t (value 7) w) (hs : r.TightTwo t p b) :
    prob (p r.d) b * prob (p r.f) b ≤ 4/9 := by
  obtain ⟨u,q,v,H,he⟩ := data_of hw ht hs
  rw [he,←sq]
  exact (pow_le_pow_left₀ (prob_nonneg _ _) H.spoke 2).trans (by norm_num)

theorem exact (hw : Wing p r a) (ht : Least p t (value 7) w)
    {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x) :
    value 7 ≤ headScore 2 x (pairBias x) := by
  obtain ⟨b,hs⟩ := hw.tight ht
  have hh := hs.bound ht.admissible (spoke_bound hw ht hs) hx he
  rwa [ht.balancedH,ht.balancedT,min_self] at hh

theorem two_tips (ht : Least p t (value 7) w)
    (hd : r.d ∈ live p) (hm : r.e ∈ live p) (hf : r.f ∈ live p)
    (hi : Tip p r.i r.j r.k) (hj : Tip p r.j r.i r.k)
    {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x) :
    value 7 ≤ headScore 2 x (pairBias x) := by
  by_cases hk : Tip p r.k r.i r.j
  · exact (three_tips ht.admissible r hi hj hk).bound ht hx he
  unfold Tip at hk
  push Not at hk
  obtain ⟨l,hl,hli,hlj⟩ := hk
  have hw : Wing p r (spoke r.k l) := by
    refine ⟨hd,hm,hf,hl.2,hi,hj,?_,?_,?_⟩
    · simp [spoke,hl.1]
    · simp [spoke,hl.1,r.ki.symm,Ne.symm hli]
    · simp [spoke,hl.1,r.jk,Ne.symm hlj]
  exact Petal.exact hw ht hx he

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
