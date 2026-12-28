import PorchUse
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {p : Bias} {t : Tab} {b : Bool} {i : Player} {S : Team} {F G : Kernel}
  {s x y m n l d u X Y w : ℝ} {r : Triangle}

def front (s x y m n : ℝ) := s^3*x*y*((1+m)/2)*((11+89*n)/100)

lemma topline (h : Range s x y) (hm : m ∈ Set.Icc (0:ℝ) 1)
    (hn : n ∈ Set.Icc (0:ℝ) 1) :
    front s x y m n ∈ Set.Icc (0:ℝ) 1 := by
  have he : s^3*x*y ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (mul_nonneg (pow_nonneg h.hs.1.le _) h.hx.1.le) h.hy.1.le,
      mul_le_one₀ (mul_le_one₀ (pow_le_one₀ h.hs.1.le h.hs.2.le) h.hx.1.le h.hx.2)
        h.hy.1.le h.hy.2⟩
  have hu : (1+m)/2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by linarith [hm.1],by linarith [hm.2]⟩
  have hv : (11+89*n)/100 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by linarith [hn.1],by linarith [hn.2]⟩
  exact ⟨mul_nonneg (mul_nonneg he.1 hu.1) hv.1,
    mul_le_one₀ (mul_le_one₀ he.2 hu.1 hu.2) hv.1 hv.2⟩

lemma near_cmp (h : Range s x y) (hg : Near s x y)
    (hm : m∈Set.Icc y 1) (hn : n∈Set.Icc x 1) :
    Real.sqrt m * rate (1/2) n ≤ (1+m)/2*((11+89*n)/100) := by
  have hu := (lt_div_iff₀ h.hy.1).mp hg.2.1
  have hv : 9409/10000 ≤ n := by linarith only [hu,hg.2.2,hn.1]
  have he : Real.sqrt m ≤ (1+m)/2 := by
    have hp := h.hy.1.le.trans hm.1
    linarith only [sq_nonneg (1-Real.sqrt m),Real.sq_sqrt hp]
  exact mul_le_mul he (rate_near ⟨hv,hn.2⟩) (rate_nn _ _) (by linarith [h.hy.1,hm.1])

lemma back_line (h : Range s x y) (hg : Near s x y)
    (hm : m∈Set.Icc y 1) (hn : n∈Set.Icc x 1) (hj : 0<J s x y)
    (hy : (1-(1/2)*x)*(1+2/5*(1-y))*Y ≤ load (2/5) m*(1-(1/2)*n)*(1-l)^2) :
    s * (J s x y * Y) ≤ (s*(1-s^2)-2*(1-s)*front s x y m n)*(1-l)^2 := by
  have hu := flat_ok h hg hm hn
  have hf := load_near (show m∈Set.Icc (0:ℝ) 1 from ⟨h.hy.1.le.trans hm.1,hm.2⟩)
  have hv := hy.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hf (show 0 ≤ 1-(1/2)*n by linarith [hn.2])) (sq_nonneg _))
  have hp : 0 < (1-(1/2)*x)*(1+2/5*(1-y)) :=
    mul_pos (by linarith [h.hx.2]) (by linarith [h.hy.2])
  apply le_of_mul_le_mul_left _ hp
  unfold flat at hu
  unfold front
  linarith only [mul_le_mul_of_nonneg_left hv (mul_pos h.hs.1 hj).le,
    mul_nonneg (mul_nonneg h.hs.1.le (sq_nonneg (1-l))) hu]

lemma tangent_exact (hs : 0<s) (hx : X∈Set.Icc (0:ℝ) 1)
    (hl : l ∈ Set.Icc (0:ℝ) 1)
    (ha : value 7 ≤ X*l^2)
    (hb : s*value 7 ≤ (s*(1-s^2)-2*(1-s)*X)*(1-l)^2)
    (hu : u ∈ Set.Ioo (0:ℝ) 1) (he : rootEq u) :
    value 7 ≤ headScore 2 u (pairBias u) := by
  have hX := cr_cube hx.1
  have hr := cr_nonneg hx.1
  have hg : cr X ∈ Set.Icc (0:ℝ) 1 :=
    ⟨hr,cube_le hr (by rw [hX,one_pow];exact hx.2)⟩
  have hh : s*(1-s^2)-2*(1-s)*X ≤ s*triB (cr X) := by
    unfold triB
    linarith only [hX,congrArg (fun t => s*t) hX,
      mul_nonneg (sq_nonneg (cr X-s)) (show 0≤2*cr X+s by linarith)]
  have ht : value 7 ≤ triB (cr X)*(1-l)^2 := by
    apply le_of_mul_le_mul_left _ hs
    rw [←mul_assoc]
    exact hb.trans (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
  apply le_trans _ (balanced_dominates (m:=2) (by decide) hu rfl ((balance hu).mp he) hg hl)
  exact le_min (by rw [headScore,hX];exact ha) ht

theorem Setup.exact (H : Setup p t i S b F G s x y)
    (hu : u ∈ Set.Ioo (0:ℝ) 1) (he : rootEq u) :
    value 7 ≤ headScore 2 u (pairBias u) := by
  have hc : (1/2:ℝ)∈Set.Icc (0:ℝ) (1/2) := by norm_num
  obtain ⟨l,hl,h1,h2⟩ := H.dual (a:=2/5) (by norm_num) hc (rate_nn _ _) (H.offer hc)
  have hm : avg p F∈Set.Icc y 1 := ⟨H.m,H.prior.1.2⟩
  have hn : avg p G∈Set.Icc x 1 := ⟨H.n,H.prior.2.2⟩
  apply tangent_exact H.range.hs.1 (topline H.range H.prior.1 H.prior.2) hl _ _ hu he
  · rw [H.bright]
    have hp := mul_nonneg (mul_nonneg (pow_nonneg H.range.hs.1.le 3) H.range.hx.1.le)
      H.range.hy.1.le
    have hh := near_cmp H.range H.near hm hn
    have hv := mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_right hh (sq_nonneg _))) hp
    unfold front;linarith only [hv]
  rw [H.dull]
  apply back_line H.range H.near hm hn H.jpos
  exact (mul_le_mul_of_nonneg_right (H.range.guard_le (by norm_num) hc.1) H.pos.le).trans h2

theorem Full.bound (f : Full r b p t) (ht : Least p t (value 7) w)
    (hu : u ∈ Set.Ioo (0:ℝ) 1) (he : rootEq u) :
    value 7 ≤ headScore 2 u (pairBias u) := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := prepared f ht
  exact h.exact hu he

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
