import ProductAssoc

/-! One increasing score is enough to preserve two expectations
by a two-point law supported on a chain. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Ordered
open BinaryReduction (I rect_mix)
noncomputable section
open Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F G : Kernel ι} {p : Bias ι}

def rate (F G : Kernel ι) (x : Roll ι) :=
  if F x<0 then max (G x) 0 / (-F x) else 0

def levels (x : Roll ι) := Finset.univ.filter fun y : Roll ι => y ≤ x

lemma self (x : Roll ι) : x∈levels x := by simp [levels]

def price (F G : Kernel ι) (x : Roll ι) :=
  (levels x).sup' ⟨x,self x⟩ (rate F G)

lemma above (F G : Kernel ι) (x : Roll ι) : rate F G x ≤ price F G x :=
  Finset.le_sup' (rate F G) (self x)

lemma price_nn (F G : Kernel ι) (x : Roll ι) : 0≤price F G x := by
  refine le_trans ?_ (above F G x)
  unfold rate
  split
  · next h => exact div_nonneg (le_max_right _ _) (neg_pos.mpr h).le
  exact le_rfl

lemma increasing (F G : Kernel ι) : Monotone (price F G) := by
  intro x y h
  refine Finset.sup'_le _ _ ?_
  intro z hz
  have hz' : z≤x := by simpa [levels] using hz
  have hzy : z∈levels y := by simpa [levels] using hz'.trans h
  exact Finset.le_sup' (rate F G) hzy

def NoTrade (F G : Kernel ι) :=
  ∀ x y, y≤x → max (F x) 0*max (G y) 0 ≤ max (-F y) 0*max (-G x) 0

lemma cover (hf : Monotone F) (hp : 0<avg p F) (h : NoTrade F G)
    (x : Roll ι) : price F G x*F x+G x ≤ 0 := by
  have htop : 0<F ⊤ := by
    have hv : avg p F ≤ avg p (fun _ => F ⊤) := avg_mono p (fun y => hf (le_top (a:=y)))
    rw [avg_const] at hv
    exact hp.trans_le hv
  rcases lt_trichotomy (F x) 0 with hn|he|hn
  · have hz := above F G x
    rw [rate,if_pos hn,div_le_iff₀ (neg_pos.mpr hn)] at hz
    linarith only [hz,le_max_left (G x) 0]
  · have hs := h ⊤ x le_top
    rw [he,neg_zero,max_self,zero_mul,max_eq_left htop.le] at hs
    have hh := le_of_mul_le_mul_left (show F ⊤*max (G x) 0≤F ⊤*0 by simpa using hs) htop
    rw [he,mul_zero,zero_add]
    exact (le_max_left _ _).trans hh
  have hG : G x ≤ 0 := by
    have hs := h x x le_rfl
    rw [max_eq_left hn.le,max_eq_right (neg_nonpos.mpr hn.le),zero_mul] at hs
    exact (le_max_left _ _).trans (le_of_mul_le_mul_left (by simpa using hs :
      F x*max (G x) 0≤F x*0) hn)
  suffices price F G x ≤ -G x / F x by
    have ht := (le_div_iff₀ hn).mp this
    linarith only [ht]
  refine Finset.sup'_le _ _ ?_
  intro y hy
  unfold rate
  split
  · next h1 =>
    have hs := h x y (by simpa [levels] using hy)
    rw [max_eq_left hn.le,max_eq_left (neg_pos.mpr h1).le,
      max_eq_left (neg_nonneg.mpr hG)] at hs
    rw [div_le_div_iff₀ (neg_pos.mpr h1) hn]
    linarith only [hs]
  exact div_nonneg (neg_nonneg.mpr hG) hn.le

theorem improve (hf : Monotone F) (hp : 0<avg p F) (hg : 0<avg p G) :
    ∃ (x y : Roll ι) (a : I), y≤x ∧
      0<(a:ℝ)*F x+(1-(a:ℝ))*F y ∧
      0<(a:ℝ)*G x+(1-(a:ℝ))*G y := by
  by_contra hn
  have he : NoTrade F G := by
    intro x y hy
    by_contra! h
    obtain ⟨a,h1,h2⟩ := rect_mix h
    exact hn ⟨x,y,a,hy,h1,h2⟩
  have h0 := avg_mono p (f:=fun x => price F G x*F x+G x) (g:=fun _ => 0)
    (cover hf hp he)
  rw [avg_add,avg_const] at h0
  have h1 := harris (increasing F G) hf p
  have h2 := mul_nonneg (avg_nonneg (price_nn F G) p) hp.le
  linarith only [h0,h1,h2,hg]

theorem comparable (p : Bias ι) (F G : Kernel ι) (hf : Monotone F) :
    ∃ (x y : Roll ι) (a : I), y≤x ∧
      avg p F≤(a:ℝ)*F x+(1-(a:ℝ))*F y ∧
      avg p G≤(a:ℝ)*G x+(1-(a:ℝ))*G y := by
  let D := (Roll ι × Roll ι) × I
  let mix (f : Kernel ι) (z : D) := (z.2:ℝ)*f z.1.1+(1-(z.2:ℝ))*f z.1.2
  let R (z : D) := min (mix F z-avg p F) (mix G z-avg p G)
  have hm (f : Kernel ι) : Continuous (mix f) := by
    have hF : Continuous f := continuous_of_discreteTopology
    exact (continuous_subtype_val.comp continuous_snd).mul
      (hF.comp (continuous_fst.comp continuous_fst)) |>.add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
        (hF.comp (continuous_snd.comp continuous_fst)))
  have hr : Continuous R := ((hm F).sub continuous_const).min ((hm G).sub continuous_const)
  let A : Set D := {z | z.1.2≤z.1.1}
  have hA : A.Nonempty := ⟨((⊤,⊥),0),show (⊥ : Roll ι)≤⊤ from bot_le⟩
  have hC : IsClosed A :=
    (isClosed_discrete (s:={x : Roll ι × Roll ι | x.2≤x.1})).preimage continuous_fst
  obtain ⟨z,hz,hmax⟩ := hC.isCompact.exists_isMaxOn hA hr.continuousOn
  have he : 0≤R z := by
    by_contra! hn
    let f := fun x => F x-(R z+avg p F)
    let g := fun x => G x-(R z+avg p G)
    have h1 : 0<avg p f := by unfold f; rw [avg_sub,avg_const];linarith
    have h2 : 0<avg p g := by unfold g; rw [avg_sub,avg_const];linarith
    obtain ⟨x,y,a,hy,hf',hg'⟩ := improve (F:=f) (fun _ _ h => sub_le_sub (hf h) le_rfl) h1 h2
    have hle : R ((x,y),a)≤R z := hmax (show ((x,y),a)∈A from hy)
    apply hle.not_gt
    apply lt_min
    · unfold f at hf'; dsimp only [mix]; linarith only [hf']
    unfold g at hg'; dsimp only [mix]; linarith only [hg']
  obtain ⟨h1,h2⟩ := le_min_iff.mp he
  exact ⟨_,_,_,hz,sub_nonneg.mp h1,sub_nonneg.mp h2⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Ordered
