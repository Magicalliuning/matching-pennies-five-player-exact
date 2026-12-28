import OneHighOptions
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.OneHigh
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {r : Triangle} {t : Tab} {b : Bool} {F G : Kernel}
  {s x y z m n v' h k l D K M w : ℝ}
open TwoHigh (meanNum front slopeX slopeY goal gain)

lemma Model.skip_half (H : Model x y s h k z l m n) :
    619*(3-h)*massD x y s h k<2000*gain x y s := by
  have hu : 0<3-h := by linarith only [H.hi]
  have hg : 0<gain x y s := mul_pos (mul_pos (by norm_num) H.h0.front_pos) H.jpos
  linarith only [mul_lt_mul_of_pos_left H.obstruction hu,
    mul_le_mul_of_nonneg_right H.over hg.le]

lemma Model.skip_low (H : Model x y s h k z l m n) {q : ℝ}
    (hq : q<1) (hc : Cost x y s h k q m n) :
    619*levy x y s h k q < 9000*gain x y s*(1-q)^2 := by
  by_contra! he
  unfold Cost at hc
  have hn := mul_le_mul_of_nonneg_right he (mul_pos H.hm.1 H.hn.1).le
  linarith only [hn,hc,mul_lt_mul_of_pos_right H.obstruction (pow_pos (sub_pos.mpr hq) 2)]

theorem Model.bound (H : Model x y s h 1 z l m n) (hr : Range x y s h)
    {j : ℝ} (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    value 7 ≤ headScore 2 j (pairBias j) := by
  have hu : x*s<1 := H.lo'
  have hh : z≤x*s := by simpa using H.bands.1
  obtain ⟨q,hq,hc⟩ := H.extreme ⟨hh,hu⟩
  have hl : q<1 := hq.elim (fun e => e.trans_lt zero_lt_one) (fun e => e.trans_lt hu)
  exact H.exact hl hc (((choose hr hq).resolve_left H.skip_half.not_ge).resolve_left
    (H.skip_low hl hc).not_ge) hj he

theorem State.right (H : State r t p b x y s h 1)
    {j : ℝ} (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    value 7 ≤ headScore 2 j (pairBias j) := by
  obtain ⟨α,β,g,hd⟩ := H.optimal
  obtain ⟨_,he'⟩ := H.entry
  have hh := range_of hd he' H.order H.ha (by simpa only [one_mul] using H.hb)
  obtain ⟨_,_,hm,_⟩ := H.model
  exact hm.bound hh hj he

theorem right (H : Live p t r b) (ht : Least p t (value 7) w)
    (ho : prob (p r.d) b≤prob (p r.f) b)
    (hv : v r t p b b=back t p b r.teamᶜ)
    {j : ℝ} (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    value 7 ≤ headScore 2 j (pairBias j) := by
  obtain ⟨s,h,k,h0⟩ := State.build H ht ho
  have hh : k=1 := by
    apply mul_right_cancel₀ h0.base.bpos.ne'
    rw [←h0.hb,one_mul,hv]
  subst k
  exact h0.right hj he

theorem forced_large (H : Live p t r b) (ht : Least p t (value 7) w)
    (ho : prob (p r.d) b≤prob (p r.f) b)
    {j : ℝ} (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j)
    (hv : headScore 2 j (pairBias j)<value 7) :
    4≤(ports p r.j).card ∧ v r t p b b<back t p b r.teamᶜ := by
  have hu : v r t p b b<back t p b r.teamᶜ := lt_of_le_of_ne
    (TwoHigh.u_less r ht.admissible p b b).2 (fun h => hv.not_ge (right H ht ho h hj he))
  refine ⟨?_,hu⟩
  by_contra! hn
  exact hu.ne (Opposition.high_right H ht (by omega))


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.OneHigh
