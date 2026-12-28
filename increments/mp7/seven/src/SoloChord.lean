import SoloOpen
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {a b m n u v t y r s M D : ℝ}

def budget (a b u v : ℝ) := (1+a*u)*(1+b*v)

lemma chord {x z : ℝ} (hx : x≤y) (hz : y≤z)
    (l : (r*x+s)^2 ≤ x*M^2) (h : (r*z+s)^2 ≤ z*M^2)
    (hn : 0 ≤ D) (he : D ≤ r*y+s) :
    D^2 ≤ y*M^2 := by
  apply (pow_le_pow_left₀ hn he 2).trans
  rcases (hx.trans hz).eq_or_lt with h0|h0
  · rw [le_antisymm (hz.trans_eq h0.symm) hx];exact l
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h0)
  linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hz),
    mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hx),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h0.le) (sq_nonneg r))
      (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hz))]

lemma axis (hu : u ≤ 1) (ha : a^2*u ≤ 1) : u*(1+a)^2 ≤ (1+a*u)^2 := by
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ha)]

lemma corner (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (ha : a^2*u ≤ 1) (hb : b^2*v ≤ 1) :
    (u*v*(1+a)*(1+b))^2 ≤ u*v*budget a b u v^2 := by
  have h := mul_le_mul (axis hu.2 ha) (axis hv.2 hb)
    (mul_nonneg hv.1 (sq_nonneg _)) (sq_nonneg _)
  unfold budget
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hu.1 hv.1)]

lemma second (hu : u ∈ Set.Icc (0:ℝ) 1) (ha : a^2*u ≤ 1) (b v : ℝ) :
    (u*(1+a)*(1+b*v))^2 ≤ u*budget a b u v^2 := by
  unfold budget
  linarith only [mul_le_mul_of_nonneg_right (axis hu.2 ha)
    (mul_nonneg hu.1 (sq_nonneg (1+b*v)))]

lemma third (hu : u ≤ 1) (hv : v ≤ 1)
    (hc : (budget a b u v-1)^2 ≤ u+v-u*v) :
    (budget a b u v-1+(u+v-u*v))^2 ≤ (u+v-u*v)*budget a b u v^2 := by
  have h0 : 0 ≤ 1-(u+v-u*v) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
  linarith only [mul_le_mul_of_nonneg_left hc h0]

structure Legal (a b u v : ℝ) : Prop where
  apos : 0 ≤ a
  bpos : 0 ≤ b
  order : b ≤ a
  first : a^2*u ≤ 1
  next : b^2*v ≤ 1
  last : (budget a b u v-1)^2 ≤ u+v-u*v

theorem weighted_event (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hl : Legal a b u v) (hd : 0 ≤ D)
    (h1 : D ≤ (1+a)*(1+b)*y)
    (h2 : D ≤ (1+a)*y+(1+a)*b*(u*v))
    (h3 : D ≤ (1+b)*y+((a-b)*u+(1+a)*b*(u*v)))
    (h4 : D ≤ y+(budget a b u v-1)) :
    D^2 ≤ y*budget a b u v^2 := by
  have hc := corner hu hv hl.first hl.next
  have hs := second hu hl.first b v
  have ht := third hu.2 hv.2 hl.last
  rcases le_or_gt y (u*v) with h|h
  · apply chord (r:=(1+a)*(1+b)) (s:=0) hy.1 h _ _ hd (by simpa using h1)
    · simp
    · linarith only [hc]
  rcases le_or_gt y u with h'|h'
  · apply chord h.le h' _ _ hd h2
    · linarith only [hc]
    · linarith only [hs]
  rcases le_or_gt y (u+v-u*v) with he|he
  · apply chord h'.le he _ _ hd h3
    · linarith only [hs]
    · unfold budget at ht ⊢
      linarith only [ht]
  apply chord (r:=1) (s:=budget a b u v-1) he.le hy.2 _ _ hd (by simpa using h4)
  · linarith only [ht]
  · simp [show 1+(budget a b u v-1)=budget a b u v by ring]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
