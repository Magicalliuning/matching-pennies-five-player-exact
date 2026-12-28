import EqualTree
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Equal
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool}
  {x s h q y l m n d j z a v w : ℝ}

def den (x s h : ℝ) := x*(1-s)+2*(1-x)*h
def pre (x s : ℝ) := 1-(2*x-1)*s
def num (x s : ℝ) := x*x*x*pre x s
def cash (x s : ℝ) := 1-x*x-2*x*x*(1-x)*s
def gain (x s : ℝ) := 8*num x s*cash x s
def norm (x : ℝ) := 2*(1-x)
def need (x s h q : ℝ) := den x s h*q*q-x*(1-s)
def share (x s h : ℝ) := den x s h*(x*pre x s-den x s h*(1-2*(1-x)*s))
def divide (x s h : ℝ) := pre x s*(pre x s-x*den x s h)
def alpha (x s : ℝ) := 2*(1-x)*num x s
def beta (x s : ℝ) := x*cash x s
def eta (q : ℝ) := 50+7*q

structure Hull (x s h q : ℝ) : Prop where
  hx : x∈Set.Ioo (0:ℝ) 1
  hs : s∈Set.Ioo (31/100:ℝ) 1
  hh : h∈Set.Ioc (x*s) 1
  hq : q∈Set.Ioo (0:ℝ) 1
  lower : 0≤need x s h q
  upper : need x s h q<x*s*norm x

lemma Hull.spos (H : Hull x s h q) : 0<s := lt_trans (by norm_num) H.hs.1
lemma Hull.hpos (H : Hull x s h q) : 0<h := (mul_pos H.hx.1 H.spos).trans H.hh.1
lemma Hull.npos (H : Hull x s h q) : 0<norm x := mul_pos (by norm_num) (sub_pos.mpr H.hx.2)
lemma Hull.dpos (H : Hull x s h q) : 0<den x s h :=
  add_pos (mul_pos H.hx.1 (sub_pos.mpr H.hs.2)) (mul_pos H.npos H.hpos)
lemma Hull.wpos (H : Hull x s h q) : 0<pre x s := by
  unfold pre
  linarith only [H.hs.2,mul_pos H.spos (sub_pos.mpr H.hx.2)]
lemma Hull.ppos (H : Hull x s h q) : 0<num x s :=
  mul_pos (mul_pos (mul_pos H.hx.1 H.hx.1) H.hx.1) H.wpos
lemma Hull.apos (H : Hull x s h q) : 0<alpha x s := mul_pos H.npos H.ppos
lemma Hull.change (H : Hull x s h q) : 0<pre x s-x*den x s h := by
  unfold pre den
  have hh := mul_pos (sq_pos_of_pos (sub_pos.mpr H.hx.2)) (add_pos zero_lt_one H.spos)
  have hu := mul_nonneg (mul_pos H.hx.1 (sub_pos.mpr H.hx.2)).le (sub_nonneg.mpr H.hh.2)
  linarith only [hh,hu]
lemma Hull.rpos (H : Hull x s h q) : 0<divide x s h := mul_pos H.wpos H.change

structure Near (x s h q : ℝ) : Prop where
  hh : 6≤7*h
  first : 50*alpha x s*(12-7*h)≤7*beta x s*den x s h*eta q
  last : 0≤7*alpha x s*h*(5-q*q)-
    2*(1-x)*x*x*q*den x s h*(h-x*s)*eta q*(5-q*q)-beta x s*den x s h*eta q*q

inductive Answer (x s h q : ℝ) : Prop where
  | short : 8000*x*x*cash x s≤619 → Answer x s h q
  | j : 1000*gain x s*divide x s h ≤
      619*den x s h*((3-3*h)*divide x s h+share x s h) → Answer x s h q
  | k : 101*1000*gain x s*divide x s h ≤
      619*den x s h*50*((7-8*h)*divide x s h+3*share x s h) → Answer x s h q
  | low : 400*1000*gain x s*norm x≤619*den x s h*(100+231*q*q)*
      (4*norm x-4*need x s h q) → Answer x s h q
  | lowc : 400*1000*gain x s*norm x*(1+x)≤619*den x s h*(100+231*q*q)*
      ((4*norm x-2*need x s h q)*(1+x)-2*x*s*norm x) → Answer x s h q
  | sqr : 5*1000*gain x s*norm x≤619*den x s h*(1+q)*
      ((9-4*h)*norm x-14*need x s h q) → Answer x s h q
  | half : 20*1000*gain x s*norm x≤619*den x s h*(4+3*q)*
      ((9-4*h)*norm x-7*need x s h q) → Answer x s h q
  | near : Near x s h q → Answer x s h q

open FourDim FourDim.Law
lemma leftward {B : Petal.Segment} (hx : B.inside x) : ∃ y<x, B.inside y := by
  obtain ⟨h0,h1,h2⟩ := hx
  obtain ⟨y,hp,hq⟩ := exists_between ((div_lt_iff₀ h0).mpr (by linarith only [h1]) :
    (B.small:ℝ)/B.scale<x)
  exact ⟨y,hq,h0,by linarith only [(div_lt_iff₀ h0).mp hp],
    (mul_le_mul_of_nonneg_left hq.le h0.le).trans h2⟩

lemma not_bad (H : Hull x s h q) {B : Region}
    (hb : Law.on B ⟨x,s,h,q⟩) (ht : testAt B .bad=true) : False := by
  obtain ⟨y,hy,hi⟩ := leftward hb.1
  have he : Law.on B ⟨y,s,h,q⟩ := ⟨hi,hb.2⟩
  unfold testAt at ht
  rw [Bool.and_eq_true] at ht
  have hh := Law.nonneg he ht.1
  simp only [main,cpU,cpD,Law.minus,eval,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at hh
  have hl := H.lower
  unfold need den at hl
  have hp := mul_pos (sub_pos.mpr hy) (mul_pos H.hpos (mul_pos H.hq.1 H.hq.1))
  have hu := mul_nonneg (mul_pos (sub_pos.mpr hy) (sub_pos.mpr H.hs.2)).le
    (sub_nonneg.mpr (mul_le_one₀ H.hq.2.le H.hq.1.le H.hq.2.le))
  linarith only [hh,hl,hp,hu]



set_option maxHeartbeats 2400000 in
theorem options (H : Hull x s h q) : Answer x s h q := by
  have h0 : Law.on boxR ⟨x,s,h,q⟩ := by
    norm_num [Law.on,boxR,Petal.Segment.inside]
    exact ⟨⟨H.hx.1,H.hx.2.le⟩,⟨H.spos,H.hs.2.le⟩,⟨H.hpos,H.hh.2⟩,H.hq.1,H.hq.2.le⟩
  obtain ⟨B,r,hb,ht⟩ := FourDim.cover h0 certR
  have hc := ht
  unfold testAt at ht
  rw [Bool.and_eq_true] at ht
  have hp := Law.nonneg hb ht.1
  cases r with
  | bad => exact (not_bad H hb hc).elim
  | sm =>
    simp only [main,Law.minus,eval,Nat.cast_ofNat] at hp
    exfalso;linarith only [hp,H.hs.1]
  | ex =>
    simp only [main,Law.minus,eval] at hp
    exact (H.hh.1.not_ge (sub_nonneg.mp hp)).elim
  | top =>
    simp only [main,cpN,cpU,cpD,Law.minus,eval,Nat.cast_one,Nat.cast_ofNat] at hp
    exact (H.upper.not_ge (sub_nonneg.mp hp)).elim
  | short =>
    simp only [main,cpJ,Law.minus,eval,Nat.cast_one,Nat.cast_ofNat] at hp
    exact .short (sub_nonneg.mp hp)
  | j =>
    simp only [main,cpD,cpR,cpC,cpG,cpT,cpJ,cpW,Law.minus,eval,Nat.cast_one,Nat.cast_ofNat] at hp
    exact .j (sub_nonneg.mp hp)
  | k =>
    simp only [main,cpD,cpR,cpC,cpG,cpT,cpJ,cpW,Law.minus,eval,Nat.cast_one,Nat.cast_ofNat] at hp
    exact .k (sub_nonneg.mp hp)
  | low =>
    simp only [main,cpU,cpN,cpD,cpG,cpT,cpJ,cpW,Law.minus,eval,Nat.cast_one,Nat.cast_ofNat] at hp
    exact .low (sub_nonneg.mp hp)
  | lowc =>
    simp only [main,cpU,cpN,cpD,cpG,cpT,cpJ,cpW,Law.minus,eval,Nat.cast_one,Nat.cast_ofNat] at hp
    exact .lowc (sub_nonneg.mp hp)
  | sqr =>
    simp only [main,cpU,cpN,cpD,cpG,cpT,cpJ,cpW,Law.minus,eval,Nat.cast_one,Nat.cast_ofNat] at hp
    exact .sqr (sub_nonneg.mp hp)
  | half =>
    simp only [main,cpU,cpN,cpD,cpG,cpT,cpJ,cpW,Law.minus,eval,Nat.cast_one,Nat.cast_ofNat] at hp
    exact .half (sub_nonneg.mp hp)
  | near =>
    rw [testAt,Bool.and_eq_true,Bool.and_eq_true] at hc
    have h1 := Law.nonneg hb hc.2.1
    have h2 := Law.nonneg hb hc.2.2
    simp only [main,first,last,cpA,cpB,cpD,cpE,cpT,cpJ,cpW,Law.minus,eval,Nat.cast_one,
      Nat.cast_ofNat] at hp h1 h2
    exact .near ⟨sub_nonneg.mp hp,sub_nonneg.mp h1,h2⟩


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Equal
