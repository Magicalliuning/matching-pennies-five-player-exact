import TiltFinner
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

def W (s x y : ℝ) := 1-s*x*y
def J (s x y : ℝ) := price (s*x) (s*y)
def gain (s x y : ℝ) := 8*s^3*x*y*J s x y
def away (s x y : ℝ) := 1-s^2*x*(1-s*y)*(1-y)
def adjusted (s x y : ℝ) := x/(y*away s x y)
def guard (s x y a c : ℝ) :=
  (1-c*x)*(1+a*(1-y))+a*c*s*x*y*(1-y)*(1-x)/W s x y
def pen (s x y : ℝ) := (1-y)*(1-s*y)/W s x y
def factor (s x y : ℝ) := 1+7/2*pen s x y
def Q (n : ℝ) := (1+(1-n)^2)/2
def Near (s x y : ℝ) := s ∈ Set.Ioc (1/2:ℝ) (17/25) ∧ 97/100 < x/y ∧ 97/100 < y
def Take (s x y a P c : ℝ) :=
  gain s x y*P*c ≤ Petal.target*guard s x y a (1/2)
def Transfer (s x y c : ℝ) :=
  gain s x y*factor s x y*(1-c*adjusted s x y) ≤
    Petal.gain (s*y) (adjusted s x y)*guard s x y 2 c
def Backup (s x y : ℝ) :=
  2/3 ≤ s*y ∧ adjusted s x y ≤ 1 ∧ Transfer s x y (11/50) ∧
    (Transfer s x y 0 ∨ gain s x y*factor s x y*(655/1000) ≤ Petal.target*guard s x y 2 0)

def Options (s x y : ℝ) : Prop :=
  Take s x y (2/5) 1 (514/1000) ∨ Take s x y (2/5) 1 (Q x) ∨
  Take s x y (3/4) (1067/1000) (514/1000) ∨ Take s x y 2 (factor s x y) (514/1000) ∨
  Near s x y ∨ Backup s x y

structure Range (s x y : ℝ) : Prop where
  hs : s ∈ Set.Ioo (0:ℝ) 1
  hx : x ∈ Set.Ioc (0:ℝ) 1
  hy : y ∈ Set.Ioc (0:ℝ) 1
  order : x ≤ y

variable {s x y c : ℝ}

lemma Range.p (h : Range s x y) : s*x ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨mul_pos h.hs.1 h.hx.1,(mul_le_of_le_one_right h.hs.1.le h.hx.2).trans_lt h.hs.2⟩
lemma Range.q (h : Range s x y) : s*y ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨mul_pos h.hs.1 h.hy.1,(mul_le_of_le_one_right h.hs.1.le h.hy.2).trans_lt h.hs.2⟩
lemma Range.wpos (h : Range s x y) : 0<W s x y :=
  sub_pos.mpr ((mul_le_of_le_one_right h.p.1.le h.hy.2).trans_lt h.p.2)
lemma Range.away_pos (h : Range s x y) : 0 < away s x y := by
  have hh : 0 < s^2*x := mul_pos (pow_pos h.hs.1 _) h.hx.1
  have h0 : s^2*x<1 := (mul_le_of_le_one_right (sq_nonneg _) h.hx.2).trans_lt
    (by simpa using pow_lt_pow_left₀ h.hs.2 h.hs.1.le (by decide : (2:ℕ)≠0))
  unfold away
  apply sub_pos.mpr
  exact (mul_le_of_le_one_right (mul_nonneg hh.le (sub_nonneg.mpr h.q.2.le))
    (sub_le_self _ h.hy.1.le)).trans_lt
      ((mul_le_of_le_one_right hh.le (sub_le_self _ h.q.1.le)).trans_lt h0)
lemma Range.away_le (h : Range s x y) : away s x y≤1 :=
  sub_le_self _ (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) h.hx.1.le)
    (sub_nonneg.mpr h.q.2.le)) (sub_nonneg.mpr h.hy.2))
lemma Range.rise (h : Range s x y) : x ≤ adjusted s x y :=
  (le_div_iff₀ (mul_pos h.hy.1 h.away_pos)).mpr
    (mul_le_of_le_one_right h.hx.1.le (mul_le_one₀ h.hy.2 h.away_pos.le h.away_le))
lemma Range.penalty (h : Range s x y) : 0 ≤ pen s x y :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr h.hy.2) (sub_nonneg.mpr h.q.2.le)) h.wpos.le
lemma Range.factor (h : Range s x y) : 0 < Porch.factor s x y :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by norm_num) h.penalty)

lemma Range.guard_le (h : Range s x y) {a : ℝ} (ha : 0≤a) (hc : 0≤c) :
    (1-c*x)*(1+a*(1-y))≤guard s x y a c :=
  le_add_of_nonneg_right (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg ha hc) h.hs.1.le) h.hx.1.le) h.hy.1.le)
    (sub_nonneg.mpr h.hy.2)) (sub_nonneg.mpr h.hx.2)) h.wpos.le)

lemma Range.guard_pos (h : Range s x y) {a : ℝ} (ha : 0≤a) (hc : c∈Set.Icc (0:ℝ) (1/2)) :
    0 < guard s x y a c :=
  lt_of_lt_of_le (mul_pos (Petal.cp hc h.hx.2)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha (sub_nonneg.mpr h.hy.2))))
    (h.guard_le ha hc.1)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
