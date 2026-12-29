import WingOptimize

/-! Likelihood ratio reduction with a shared tie probability. All ratios
are indexed by rolls at which the positive column is nonzero. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {F G : Kernel} {g : Gate} {a k : ℝ}

def price (F G : Kernel) (x : Roll) := G x / F x

def cut (F G : Kernel) (k : ℝ) (d : I) : Gate := fun x =>
  if F x > 0 then
    if price F G x < k then 1 else if price F G x = k then d else 0
  else 0

lemma cut_interpolate (p : Bias) (F G : Kernel) (k : ℝ) (d : I) :
    good p F (cut F G k d) =
      (1-(d:ℝ))*good p F (cut F G k 0)+(d:ℝ)*good p F (cut F G k 1) := by
  unfold good
  rw [←avg_law]
  apply congrArg (avg p)
  funext x
  unfold cut
  split_ifs <;> simp
  ring

lemma cut_low (hF : ∀ x, 0≤F x) (ha : 0<a) (hu : a≤avg p F) (G : Kernel) :
    ∃ y, 0<F y ∧ good p F (cut F G (price F G y) 0)<a ∧
      a≤good p F (cut F G (price F G y) 1) := by
  let S := Finset.univ.filter fun x => 0<F x
  have mem (x) : x∈S ↔ 0<F x := by simp [S]
  have pos : S.Nonempty := by
    by_contra! he
    have he' := avg_mono (f:=F) (g:=fun _ => 0) p (by
      intro x
      exact le_of_not_gt fun h => Finset.notMem_empty x (he ▸ (mem x).mpr h))
    rw [show avg p (fun _ => 0)=0 by simp [avg]] at he'
    exact ha.not_ge (hu.trans he')
  let T := S.filter fun y => a≤good p F (cut F G (price F G y) 1)
  have ht : T.Nonempty := by
    obtain ⟨y,hy,hmax⟩ := Finset.exists_max_image S (price F G) pos
    refine ⟨y,Finset.mem_filter.mpr ⟨hy,hu.trans (avg_mono p ?_)⟩⟩
    intro x
    rcases (hF x).eq_or_lt with h|h
    · rw [←h,mul_zero]
    rcases (hmax x ((mem x).mpr h)).eq_or_lt with he|he
    · simp [cut,h,he]
    simp [cut,h,he]
  obtain ⟨y,hy,hymin⟩ := Finset.exists_min_image T (price F G) ht
  obtain ⟨hys,hya⟩ := Finset.mem_filter.mp hy
  refine ⟨y,(mem y).mp hys,?_,hya⟩
  let U := S.filter fun z => price F G z < price F G y
  by_cases hn : U.Nonempty
  · obtain ⟨z,hz,hzmax⟩ := Finset.exists_max_image U (price F G) hn
    obtain ⟨hzs,hzy⟩ := Finset.mem_filter.mp hz
    have hl : good p F (cut F G (price F G z) 1)<a := by
      by_contra! hx
      exact hzy.not_ge (hymin z (Finset.mem_filter.mpr ⟨hzs,hx⟩))
    apply lt_of_le_of_lt _ hl
    apply avg_mono
    intro x
    apply mul_le_mul_of_nonneg_right _ (hF x)
    by_cases hm : 0<F x ∧ price F G x < price F G y
    · have hxz := hzmax x (Finset.mem_filter.mpr ⟨(mem x).mpr hm.1,hm.2⟩)
      apply le_trans (cut F G (price F G y) 0 x).property.2
      rcases hxz.eq_or_lt with he|he <;> simp [cut,hm.1,he]
    apply le_trans _ (cut F G (price F G z) 1 x).property.1
    by_cases hx : 0<F x
    · have hlt : ¬price F G x < price F G y := fun h => hm ⟨hx,h⟩
      simp [cut,hx,hlt]
    simp [cut,hx]
  have zero : (fun x => (cut F G (price F G y) 0 x:ℝ)*F x)=fun _ => 0 := by
    funext x
    by_cases hx : 0<F x
    · have hl : ¬price F G x < price F G y :=
        fun h => hn ⟨x,Finset.mem_filter.mpr ⟨(mem x).mpr hx,h⟩⟩
      simp [cut,hx,hl]
    simp [cut,hx]
  unfold good
  rw [zero]
  simpa [avg] using ha

lemma cut_cost (hF : ∀ x, 0≤F x) (hG : ∀ x, 0≤G x) (d : I)
    (he : good p F (cut F G k d)=good p F g) :
    good p G (cut F G k d)≤good p G g := by
  have point (x : Roll) :
      (cut F G k d x:ℝ)*G x - k*((cut F G k d x:ℝ)*F x) ≤
      (g x:ℝ)*G x - k*((g x:ℝ)*F x) := by
    have lo := (g x).property.1
    have hi := (g x).property.2
    rcases (hF x).eq_or_lt with hx|hx
    · simp [cut,←hx,mul_nonneg lo (hG x)]
    rcases lt_trichotomy (price F G x) k with h|h|h
    · have hh := (div_lt_iff₀ hx).mp h
      simp only [cut,hx,h,↓reduceIte,Set.Icc.coe_one]
      linarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hh.le)]
    · have hh := (div_eq_iff hx.ne').mp h
      rw [hh];ring_nf;exact le_rfl
    have hh := (lt_div_iff₀ hx).mp h
    simp only [cut,hx,not_lt.mpr h.le,h.ne',↓reduceIte,Set.Icc.coe_zero]
    linarith only [mul_nonneg lo (sub_nonneg.mpr hh.le)]
  have ht := avg_mono p point
  rw [avg_sub,avg_sub,avg_left,avg_left] at ht
  unfold good at he ⊢
  rw [he] at ht
  linarith only [ht]

theorem threshold (hF : ∀ x, 0≤F x) (hG : ∀ x, 0≤G x)
    (ha : 0<good p F g) :
    ∃ y, 0<F y ∧ ∃ d : I, good p F (cut F G (price F G y) d)=good p F g ∧
      good p G (cut F G (price F G y) d)≤good p G g := by
  have hu : good p F g ≤ avg p F :=
    avg_mono p fun x => mul_le_of_le_one_left (hF x) (g x).property.2
  obtain ⟨y,hy,hlo,hhi⟩ := cut_low hF ha hu G
  let k := price F G y
  let l := good p F (cut F G k 0)
  let u := good p F (cut F G k 1)
  have h0 : 0<u-l := sub_pos.mpr (hlo.trans_le hhi)
  let d : I := ⟨(good p F g-l)/(u-l),div_nonneg (sub_nonneg.mpr hlo.le) h0.le,
    (div_le_one h0).mpr (show good p F g-l≤u-l from by unfold u k;linarith only [hhi])⟩
  have he : good p F (cut F G k d)=good p F g := by
    rw [cut_interpolate]
    have hd : (d:ℝ)*(u-l)=good p F g-l := div_mul_cancel₀ _ h0.ne'
    unfold l u at hd
    linarith only [hd]
  exact ⟨y,hy,d,he,cut_cost hF hG d he⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool
