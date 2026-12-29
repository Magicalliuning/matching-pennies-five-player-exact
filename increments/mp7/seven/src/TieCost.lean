import TieRoots

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool.Ties
noncomputable section
variable {A C B v x : ℝ}

def q (v B A C : ℝ) := (A-v)*(B-C)-v*A
def r (v B A C : ℝ) := ((B-v)*A+v*(B+C))^3-27*v^2*C*A*B^2

lemma at_switch (hb : v<B) (hv : 0<v) (ha : 0≤A) (hc : 0≤C)
    (he : A*C=v*B) (hq : q v B A C≤0) : r v B A C≤0 := by
  have hb0 := hv.trans hb
  have h1 : (B-v)*A+v*(B+C)≤3*v*B := by unfold q at hq;linarith only [hq,he]
  have hd := sub_nonneg.mpr hb.le
  have h2 := pow_le_pow_left₀ (by positivity : 0≤(B-v)*A+v*(B+C)) h1 3
  unfold r
  linarith only [h2,congrArg (fun z => z*(v^2*B^2)) he]

lemma split_price (hv : 0<v) (hb : v<B) (ha : 0≤A) (hc : C∈Set.Icc (0:ℝ) B) :
    Prices v A B C ↔ (A*C≤v*B → q v B A C≤0) ∧ (v*B≤A*C → r v B A C≤0) := by
  constructor
  · intro H
    have h0 (h : A*C≤v*B) : q v B A C≤0 := by
      rcases le_or_gt A v with hl|hl
      · unfold q
        exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl)
          (sub_nonneg.mpr hc.2)).trans (mul_nonneg hv.le ha))
      have he := H hl hb
      rw [if_pos h] at he
      exact sub_nonpos.mpr he
    refine ⟨h0,fun hh => ?_⟩
    rcases hh.eq_or_lt with he|he
    · exact at_switch hb hv ha hc.1 he.symm (h0 he.ge)
    have h1 : v<A := lt_of_mul_lt_mul_right
      (he.trans_le (mul_le_mul_of_nonneg_left hc.2 ha)) (hv.trans hb).le
    have ht := H h1 hb
    rw [if_neg he.not_ge] at ht
    exact sub_nonpos.mpr ht
  intro H _ _
  split
  · next h => exact sub_nonpos.mp (H.1 h)
  next h => exact sub_nonpos.mp (H.2 (le_of_not_ge h))

variable {L M : Line}

def combine (v B : ℝ) (L M : Line) : Line :=
  ⟨(B-v)*L.h+v*(B+M.h),(B-v)*L.d+v*M.d⟩

def switchPoints (v B : ℝ) (L M : Line) :=
  roots (L.d*M.d) (L.d*M.h+L.h*M.d) (L.h*M.h-v*B)

def qPoints (v B : ℝ) (L M : Line) :=
  roots 0 (-2*L.d*M.d) (L.d*(B-M.h-v)-(L.h-v)*M.d)

def rPoints (v B : ℝ) (L M : Line) :=
  let W := combine v B L M
  let k := 27*v^2*B^2
  roots (3*W.d^3) (6*W.h*W.d^2-2*k*L.d*M.d)
    (3*W.h^2*W.d-k*(L.d*M.h+L.h*M.d))

def points (v B : ℝ) (L M : Line) : Finset ℝ :=
  {0,1} ∪ switchPoints v B L M ∪ qPoints v B L M ∪ rPoints v B L M

lemma size (v B : ℝ) (L M : Line) : (points v B L M).card≤7 := by
  have hh : (qPoints v B L M).card=1 := by simp [qPoints,roots]
  have h0 : (switchPoints v B L M).card≤2 := roots_size _ _ _
  have h1 : (rPoints v B L M).card≤2 := roots_size _ _ _
  have h2 : ({0,1}:Finset ℝ).card≤2 := Finset.card_le_two
  unfold points
  exact (Finset.card_union_le _ _).trans ((Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add h2 h0)) hh.le)) h1).trans (by decide))

lemma switch_mem (hl : 0<L.d) (hv : 0<v) (hb : v<B) (he : L.atT x*M.atT x=v*B) :
    x∈switchPoints v B L M := by
  apply roots_mem
  · unfold Line.atT at he
    linarith only [he]
  by_cases hm : M.d=0
  · by_cases h0 : M.h=0
    · right;right
      rw [h0,mul_zero,zero_sub]
      exact neg_ne_zero.mpr (mul_pos hv (hv.trans hb)).ne'
    right;left
    rw [hm,mul_zero,add_zero]
    exact mul_ne_zero hl.ne' h0
  exact .inl (mul_ne_zero hl.ne' hm)

lemma q_mem (hl : 0<L.d)
    (hh : IsLocalMax (fun u => q v B (L.atT u) (M.atT u)) x)
    (hp : 0<q v B (L.atT x) (M.atT x)) :
    x∈qPoints v B L M := by
  have he := hh.hasDerivAt_eq_zero ((((L.diff x).sub_const v).mul
    ((M.diff x).const_sub B)).sub ((L.diff x).const_mul v))
  apply roots_mem
  · unfold Line.atT at he
    linarith only [he]
  by_cases hm : M.d=0
  · right;right
    rw [hm,mul_zero,sub_zero]
    apply mul_ne_zero hl.ne'
    intro hu
    unfold q Line.atT at hp
    rw [hm,zero_mul,add_zero,show B-M.h=v by linarith only [hu]] at hp
    linarith only [hp,sq_nonneg v]
  exact .inr (.inl (mul_ne_zero (mul_ne_zero (by norm_num) hl.ne') hm))

lemma r_mem (hl : 0<L.d) (hm : 0≤M.d) (hv : 0<v) (hb : v<B)
    (hh : IsLocalMax (fun u => r v B (L.atT u) (M.atT u)) x) :
    x∈rPoints v B L M := by
  let W := combine v B L M
  have h1 : 0<W.d := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hb) hl)
    (mul_nonneg hv.le hm)
  have hr : (fun u => r v B (L.atT u) (M.atT u)) =
      (fun u => (W.atT u)^3-27*v^2*B^2*(L.atT u*M.atT u)) := by
    funext u
    unfold r W combine Line.atT
    dsimp only
    ring
  rw [hr] at hh
  have he := hh.hasDerivAt_eq_zero (((W.diff x).pow 3).sub
    (((L.diff x).mul (M.diff x)).const_mul (27*v^2*B^2)))
  apply roots_mem _ (.inl (show 3*W.d^3≠0 by positivity))
  norm_num [Line.atT] at he
  unfold W at he
  linarith only [he]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool.Ties
