import EqualBudget
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Equal
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool}
  {x s h q y l m n d j z a v w : ℝ}

variable {A B E P V W : ℝ}

lemma trade_line (hA : 0<A) (hB : 0<B) (hE : 0<E) (ha : 0≤a)
    (hW : 0<W-a) (hw : h≤w) (hd : 0≤d)
    (h1 : E*m≤50*w+7*d) (h2 : (W-a)*n≤W-7*(w-h)-d)
    (hf : 50*A*W≤7*B*E) :
    E*(W-a)*(A*m+B*n)≤50*A*(W-a)*h+B*E*W := by
  have he1 : 50*A*(W-a)≤7*B*E := by linarith only [hf,mul_nonneg hA.le ha]
  have he2 : 7*A*(W-a)≤B*E := by linarith only [he1,mul_pos hA hW]
  linarith only [mul_le_mul_of_nonneg_left h1 (mul_pos hA hW).le,
    mul_le_mul_of_nonneg_left h2 (mul_pos hB hE).le,
    mul_le_mul_of_nonneg_right he1 (sub_nonneg.mpr hw),mul_le_mul_of_nonneg_right he2 hd]

lemma price_line (hB : 0<B) (hE : 0<E) (hq : 0<q) (he : E=50+7*q)
    (hl : a≤q*q) (hw : 5-q*q≤W-a) (hs : 0<5-q*q)
    (hf : A*h+B-V≤P*q*q)
    (ht : 0≤7*A*h*(5-q*q)-P*q*E*(5-q*q)-B*E*q) :
    50*A*(W-a)*h+B*E*W≤E*(W-a)*V := by
  have hp : 0≤7*A*h-P*q*E := by
    apply nonneg_of_mul_nonneg_left _ hs
    linarith only [ht,mul_pos (mul_pos hB hE) hq]
  have hu : B*E*q≤(7*A*h-P*q*E)*(W-a) := by
    linarith only [ht,mul_le_mul_of_nonneg_left hw hp]
  have h1 := mul_le_mul_of_nonneg_right hu hq.le
  have h2 := mul_le_mul_of_nonneg_left hl (mul_pos hB hE).le
  have h3 := mul_le_mul_of_nonneg_right hf (mul_pos hE (hs.trans_le hw)).le
  rw [he] at h1 h2 h3 ⊢
  linarith only [h1,h2,h3]

def bench (x s h : ℝ) := x*(1-x^2)*den x s h
def repair (x s h : ℝ) := 2*(1-x)*x*x*den x s h*(h-x*s)

lemma Test.square (H : Test x s h q a d j m n l) : a≤q*q := by
  have hh := H.al
  unfold need den norm at hh
  apply le_of_mul_le_mul_left _ H.base.npos
  unfold norm
  have hq := mul_le_one₀ H.base.hq.2.le H.base.hq.1.le H.base.hq.2.le
  linarith only [hh,mul_nonneg (mul_pos H.base.hx.1 (sub_pos.mpr H.base.hs.2)).le
    (sub_nonneg.mpr hq),mul_nonneg (mul_nonneg (sub_nonneg.mpr H.base.hx.2.le)
      (sub_nonneg.mpr H.base.hh.2)) (mul_pos H.base.hq.1 H.base.hq.1).le]

lemma Hull.deficit (H : Hull x s h q) :
    alpha x s*h+beta x s*den x s h-bench x s h ≤ repair x s h*q*q := by
  have hv : alpha x s*h+beta x s*den x s h-bench x s h =
      2*(1-x)*x*x*(h-x*s)*(x*(1-s)) := by
    unfold alpha beta bench den cash num pre;ring
  rw [hv]
  have hh := H.lower
  unfold need at hh
  unfold repair
  linarith only [mul_nonneg (mul_pos (mul_pos (sub_pos.mpr H.hx.2)
    (mul_pos H.hx.1 H.hx.1)) (sub_pos.mpr H.hh.1)).le hh]

theorem Test.tangent (H : Test x s h q a d j m n l) :
    alpha x s*m+beta x s*den x s h*n≤bench x s h := by
  have ht := H.narrow
  obtain ⟨w,u,hw,hu,h1,h2⟩ := H.fees.exact ht.hh
  have he : 0<eta q := by unfold eta;have hq:=H.base.hq.1;positivity
  have hb := mul_pos (mul_pos H.base.hx.1 H.cpos) H.base.dpos
  have hq := mul_le_one₀ H.base.hq.2.le H.base.hq.1.le H.base.hq.2.le
  have hs : 0<5-q*q := by linarith only [hq]
  have hm : 5-q*q≤12-7*h-a := by linarith only [H.base.hh.2,H.square]
  have hf : 50*alpha x s*(12-7*h)≤7*(beta x s*den x s h)*eta q := by
    linarith only [ht.first]
  rw [show (12:ℝ)-7*w-u=12-7*h-7*(w-h)-u by ring] at h2
  have hl := trade_line H.base.apos (show 0<beta x s*den x s h from hb)
    he H.a0 (hs.trans_le hm) hw hu h1 h2 hf
  apply le_of_mul_le_mul_left _ (mul_pos he (hs.trans_le hm))
  exact hl.trans (price_line (show 0<beta x s*den x s h from hb)
    he H.base.hq.1 rfl H.square hm hs H.base.deficit
    (by unfold repair;linarith only [ht.last]))

theorem Test.exact (H : Test x s h q a d j m n l) {k : ℝ}
    (hk : k∈Set.Ioo (0:ℝ) 1) (he : rootEq k) : value 7≤headScore 2 k (pairBias k) := by
  let X := num x s*m/den x s h
  have hd := H.base.dpos
  have hx : X∈Set.Icc (0:ℝ) 1 := by
    have hh := mul_pos H.base.ppos H.hm.1
    refine ⟨(div_pos hh hd).le,(div_le_one hd).mpr ?_⟩
    have hu : x*pre x s<den x s h := by
      unfold pre den
      linarith only [mul_pos (sub_pos.mpr H.base.hx.2) (sub_pos.mpr H.base.hh.1)]
    have hv : num x s ≤ den x s h := by
      unfold num
      linarith only [hu,mul_le_of_le_one_left (mul_pos H.base.hx.1 H.base.wpos).le
        (mul_le_one₀ H.base.hx.2.le H.base.hx.1.le H.base.hx.2.le)]
    exact (mul_le_of_le_one_right H.base.ppos.le H.hm.2).trans hv
  have hf : den x s h*X=num x s*m := mul_div_cancel₀ _ hd.ne'
  have h1 : value 7≤X*l^2 := by
    apply le_of_mul_le_mul_left _ hd
    rw [H.hv,←mul_assoc,hf]
  apply Porch.tangent_exact H.base.hx.1 hx H.hl h1 _ hk he
  rw [H.hw]
  have hh := H.tangent
  unfold alpha beta bench at hh
  have h2 : x*(cash x s*n)≤x*(1-x^2)-2*(1-x)*X := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [hh,hf,congrArg (fun a => x*a) hf]
  rw [←mul_assoc x]
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Equal
