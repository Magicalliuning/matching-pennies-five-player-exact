import TwoHighCost
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TwoHigh
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {r : Triangle} {t : Tab} {b : Bool} {F G : Kernel}
  {s x y z m n v' h k l D K M w : ℝ}

lemma upper {A B V G : ℝ} (hd : 0<D) (ha : 0<A) (hb : 0<B) (hv : B≤V) (hk : 0<K)
    (hm : m∈Set.Ioc (0:ℝ) 1) (hn : n∈Set.Ioc (0:ℝ) 1)
    (hc : G*(m*n)≤D*K) (h1 : A*K≤(V-B)*G) (h2 : D*B*D*K≤(V*D-A)*G) :
    A*m+D*B*n≤V*D := by
  have hg := pos_of_mul_pos_right ((mul_pos ha hk).trans_le h1) (sub_nonneg.mpr hv)
  have h0 := pos_of_mul_pos_left ((mul_pos (mul_pos (mul_pos hd hb) hd) hk).trans_le h2) hg.le
  have he := mul_pos hm.1 hn.1
  have hl : A*(m*n)≤(V-B)*D := by
    apply le_of_mul_le_mul_right _ hk
    linarith only [mul_le_mul_of_nonneg_right h1 he.le,mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hv)]
  have hr : D*B*(m*n)≤V*D-A := by
    apply le_of_mul_le_mul_right _ (mul_pos hd hk)
    linarith only [mul_le_mul_of_nonneg_right h2 he.le,mul_le_mul_of_nonneg_left hc h0.le]
  rcases le_total A (D*B) with hh|hh
  · have hf := (mul_le_of_le_one_right ha.le hm.2).trans hh
    linarith only [hl,mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr hn.2)]
  have hf := (mul_le_of_le_one_right (mul_pos hd hb).le hn.2).trans hh
  linarith only [hr,mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr hm.2)]

lemma System.tangent (H : System x y s z l m n) :
    slopeX x y s*m+denom x y s*slopeY x y s*n ≤ goal x*denom x y s := by
  obtain ⟨q,hq,hc,h1,h2⟩ := H.reduce
  have hh := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) (sub_pos.mpr H.range.hx.2))
    H.range.front_pos
  have hu : slopeY x y s≤goal x := by
    apply mul_le_mul_of_nonneg_left _ H.range.hx.1.le
    unfold J dark span
    linarith only [mul_le_mul_of_nonneg_left H.range.order H.range.hx.1.le,
      mul_pos (off_pos H.range.hx H.range.hy)
        (mul_pos (mul_pos H.range.hx.1 H.range.hy.1) H.range.hs.1)]
  apply upper (A:=slopeX x y s) (B:=slopeY x y s) (G:=price x y s q) H.range.positive hh (mul_pos H.range.hx.1 H.jpos)
    hu (mul_pos (by norm_num : (0:ℝ)<9) (pow_pos (sub_pos.mpr hq) 2))
    H.hm H.hn
  · unfold Limit at hc
    linarith only [hc]
  · linarith only [h1]
  linarith only [h2]

theorem System.exact (H : System x y s z l m n) {j : ℝ} (hj : j∈Set.Ioo (0:ℝ) 1)
    (he : rootEq j) : value 7 ≤ headScore 2 j (pairBias j) := by
  let X := front x y s*m/denom x y s
  have hd := H.range.positive
  have hx : X∈Set.Icc (0:ℝ) 1 := by
    have h0 := mul_pos H.range.front_pos H.hm.1
    refine ⟨(div_pos h0 hd).le,(div_le_one hd).mpr ?_⟩
    have hu : front x y s≤denom x y s :=
      (mul_le_mul_of_nonneg_left H.range.under (mul_pos H.range.hx.1 H.range.hy.1).le).trans
        (mul_le_of_le_one_left hd.le (mul_le_one₀ H.range.hx.2.le H.range.hy.1.le H.range.hy.2.le))
    exact (mul_le_of_le_one_right H.range.front_pos.le H.hm.2).trans hu
  have hf : denom x y s*X=front x y s*m := mul_div_cancel₀ _ hd.ne'
  have h1 : value 7 ≤ X*l^2 := by
    apply le_of_mul_le_mul_left _ hd
    rw [H.hv,←mul_assoc,hf]
  apply Porch.tangent_exact H.range.hx.1 hx H.hl h1 _ hj he
  rw [H.hw]
  have ht := H.tangent
  unfold slopeX slopeY goal at ht
  have h2 : x*(J x y s*n)≤x*(1-x^2)-2*(1-x)*X := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [ht,hf,congrArg (fun a => x*a) hf]
  rw [←mul_assoc x]
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

theorem saturated_bound (h : Live p t r b) (ht : Least p t (value 7) w)
    (hc : Saturated r t p b) (ho : prob (p r.d) b≤prob (p r.f) b)
    {j : ℝ} (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    value 7 ≤ headScore 2 j (pairBias j) := by
  obtain ⟨w',ht',h'⟩ := h.replace ht
  have e := entries ht.admissible h' ht'
  obtain ⟨s,H⟩ := e.booking (h'.strict ht')
  obtain ⟨_,_,_,_,H'⟩ := system_of H e hc ho (h.top ht)
  exact H'.exact hj he


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TwoHigh
