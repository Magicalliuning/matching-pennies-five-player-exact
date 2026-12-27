import Rigidity

/-! Simultaneous first-order optimality for all active dice. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction.Optimality
open Rigidity
variable {n : ℕ}
noncomputable section

def linear (x y : ℝ) (s : ℝ) := s*x+(1-s)*y

def shift (p : Die n → I) (d : Die n) (b : Bool) (s : I) : Die n → I :=
  Function.update p d (⟨(1-(s:ℝ))*(p d:ℝ)+(s:ℝ)*(if b then 1 else 0),by
    have h := (p d).property
    have u := s.property
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte,mul_zero,mul_one,add_zero]
      <;> constructor <;> nlinarith only [h.1,h.2,u.1,u.2,mul_nonneg (sub_nonneg.mpr u.2) h.1,
        mul_nonneg (sub_nonneg.mpr u.2) (sub_nonneg.mpr h.2)]⟩ : I)

lemma shift_avg (p : Die n → I) (d : Die n) (b : Bool) (s : I) (g : Outcome n → ℝ) :
    avg (shift p d b s) g = (1-(s:ℝ))*avg p g+(s:ℝ)*avg (pin p d b) g := by
  rw [avg_split (shift p d b s) d,avg_split p d]
  unfold pin shift
  simp only [Function.update_self,Function.update_idem]
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> ring

lemma shift_pin (p : Die n → I) (d e : Die n) (b c : Bool) (s : I) (g : Outcome n → ℝ) :
    avg (pin (shift p d b s) e c) g =
       (1-(s:ℝ))*avg (pin p e c) g+(s:ℝ)*avg (pin (pin p d b) e c) g := by
  by_cases h : d=e
  · subst e
    simp only [pin,shift,Function.update_idem]
    ring
  · have he : pin (shift p d b s) e c = shift (pin p e c) d b s := by
      funext j
      by_cases hj : j = d
      · subst j
        simp [pin,shift,h]
      · simp [pin,shift,Function.update_of_ne hj]
        by_cases hje : j=e
        · subst j; simp
        · simp [hje,hj]
    have hu : pin (pin p d b) e c = pin (pin p e c) d b := by
      funext j
      by_cases hj : j = d
      · subst j; simp [pin,h]
      · by_cases hj' : j = e
        · subst j; simp [pin,hj]
        · simp [pin,hj,hj']
    rw [he,hu,shift_avg]

def step (r s : I) : I :=
  ⟨(r:ℝ)*(s:ℝ),mul_nonneg r.property.1 s.property.1,
    mul_le_one₀ r.property.2 s.property.1 s.property.2⟩

def flip (r : I) : I :=
  ⟨1-(r:ℝ),sub_nonneg.mpr r.property.2,sub_le_self _ r.property.1⟩

def path (p : Die n → I) (d e : Die n) (b c : Bool) (r s : I) :=
  shift (shift p d b (step r s)) e c (step (flip r) s)

lemma quadratic (p : Die n → I) (d e : Die n) (b c : Bool) (r : I) (g : Outcome n → ℝ) :
    ∃ k : ℝ, ∀ s : I, avg (path p d e b c r s) g =
      (1-(s:ℝ))*avg p g + (s:ℝ)*(linear (avg (pin p d b) g) (avg (pin p e c) g) r + s*k) := by
  refine ⟨(r:ℝ)*(1-r)*(avg p g-avg (pin p d b) g-avg (pin p e c) g+
    avg (pin (pin p d b) e c) g),fun s => ?_⟩
  unfold path linear
  rw [shift_avg,shift_avg,shift_pin]
  unfold step flip
  dsimp only
  ring

lemma common_step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a b : ℝ) :
    ∃ s : I, 0 < (s:ℝ) ∧ 0 < x + s*a ∧ 0 < y + s*b := by
  have h : (0:ℝ) < min 1 (min (x/(1+|a|)) (y/(1+|b|))) := by positivity
  obtain ⟨s,h0,hs⟩ := exists_between h
  obtain ⟨hl,hh⟩ := lt_min_iff.mp hs
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hh
  rw [lt_div_iff₀ (by positivity)] at ha hb
  refine ⟨⟨s,h0.le,hl.le⟩,h0,?_,?_⟩
  · change 0 < x+s*a
    nlinarith only [ha,h0,mul_le_mul_of_nonneg_left (neg_le_abs a) h0.le]
  · change 0 < y+s*b
    nlinarith only [hb,h0,mul_le_mul_of_nonneg_left (neg_le_abs b) h0.le]

lemma protect {x y a v s : ℝ} (hx : v ≤ x) (hy : 0 < y - v + s*a)
    (hs : 0 < s) (hs1 : s ≤ 1) :
    v < (1-s)*x + s*(y+s*a) := by
  nlinarith only [mul_pos hs hy,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hs1)]

theorem no_mixed_gain (p : Die n → I) (f g : Outcome n → ℝ) (v : ℝ)
    (h : ∀ q, min (avg q f) (avg q g) ≤ v)
    (hp : v ≤ min (avg p f) (avg p g)) (d e : Die n) (b c : Bool) (r : I) :
    min (linear (avg (pin p d b) f) (avg (pin p e c) f) r)
        (linear (avg (pin p d b) g) (avg (pin p e c) g) r) ≤ v := by
  by_contra! hn
  obtain ⟨x,y⟩ := lt_min_iff.mp hn
  obtain ⟨a,ha⟩ := quadratic p d e b c r f
  obtain ⟨u,hu⟩ := quadratic p d e b c r g
  obtain ⟨s,hs,hsf,hsg⟩ := common_step (sub_pos.mpr x) (sub_pos.mpr y) a u
  apply (not_lt.mpr (h (path p d e b c r s)))
  rw [ha,hu,lt_min_iff]
  exact ⟨protect (le_min_iff.mp hp).1 hsf hs s.property.2,
    protect (le_min_iff.mp hp).2 hsg hs s.property.2⟩

#print axioms no_mixed_gain

lemma supporting_weight {ι : Type} (s : Finset ι) (x y : ι → ℝ)
    (hsmall : ∀ i ∈ s, min (x i) (y i) < 0)
    (hno : ∀ i ∈ s, ∀ j ∈ s, ∀ r : I,
      min (linear (x i) (x j) r) (linear (y i) (y j) r) ≤ 0)
    (hpos : ∃ i ∈ s, 0 < x i) :
    ∃ w ∈ Set.Ioo (0:ℝ) 1, ∀ i ∈ s, linear (x i) (y i) w ≤ 0 := by
  classical
  let t := s.filter fun i => 0 < x i
  have ht : t.Nonempty := by
    obtain ⟨i,hi,hx⟩ := hpos
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,hx⟩⟩
  let u : ι → ℝ := fun i => (-y i)/(x i-y i)
  obtain ⟨a,ha,hm⟩ := Finset.exists_min_image t u ht
  obtain ⟨ha',hax⟩ := Finset.mem_filter.mp ha
  have hay : y a < 0 := (min_lt_iff.mp (hsmall a ha')).resolve_left (not_lt.mpr hax.le)
  have hd : 0 < x a-y a := by linarith
  have hw : u a ∈ Set.Ioo (0:ℝ) 1 := by
    unfold u
    exact ⟨div_pos (neg_pos.mpr hay) hd,(div_lt_one hd).mpr (by linarith)⟩
  refine ⟨u a,hw,fun i hi => ?_⟩
  by_cases hx : 0 < x i
  · have hy := (min_lt_iff.mp (hsmall i hi)).resolve_left (not_lt.mpr hx.le)
    have h := hm i (Finset.mem_filter.mpr ⟨hi,hx⟩)
    change u a ≤ -y i/(x i-y i) at h
    rw [le_div_iff₀ (by linarith : 0 < x i-y i)] at h
    unfold linear
    linarith only [h]
  have hx' := not_lt.mp hx
  by_cases hy : 0 < y i
  · have hdet : (-x i)*(-y a) ≥ x a*y i := by
      by_contra! hlt
      have hh : max (-x i) 0 * max (-y a) 0 < max (x a) 0 * max (y i) 0 := by
        rw [max_eq_left (neg_nonneg.mpr hx'),max_eq_left (neg_nonneg.mpr hay.le),
          max_eq_left hax.le,max_eq_left hy.le]
        exact hlt
      obtain ⟨r,hr1,hr2⟩ := rect_mix hh
      exact (not_lt.mpr (hno a ha' i hi r)) (lt_min_iff.mpr ⟨hr1,hr2⟩)
    unfold linear u
    field_simp
    linarith only [hdet]
  · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hw.1.le hx')
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw.2.le) (not_lt.mp hy))

lemma two_bounds {a b p v : ℝ} (hp : 0 < p) (hq : p < 1)
    (ha : a ≤ v) (hb : b ≤ v) (he : v ≤ (1-p)*a+p*b) : a=v ∧ b=v := by
  constructor
  · apply le_antisymm ha
    by_contra! l
    nlinarith only [he,mul_lt_mul_of_pos_left l (sub_pos.mpr hq),
      mul_le_mul_of_nonneg_left hb hp.le]
  · apply le_antisymm hb
    by_contra! l
    nlinarith only [he,mul_lt_mul_of_pos_left l hp,
      mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hq.le)]

lemma avg_linear (p : Die n → I) (d : Die n) (f g : Outcome n → ℝ) (w : ℝ) :
    linear (avg p f) (avg p g) w =
      (1-(p d:ℝ))*linear (avg (pin p d false) f) (avg (pin p d false) g) w +
      (p d:ℝ)*linear (avg (pin p d true) f) (avg (pin p d true) g) w := by
  rw [avg_split p d f,avg_split p d g]
  unfold linear
  ring

lemma sub_linear (a b r v : ℝ) :
    linear (a-v) (b-v) r = linear a b r - v := by unfold linear; ring

theorem active_weight (p : Die n → I) (f g : Outcome n → ℝ) (v : ℝ)
    (h : ∀ q, min (avg q f) (avg q g) ≤ v)
    (hp : v ≤ min (avg p f) (avg p g)) (hn : (live p).Nonempty)
    (hpin : ∀ d ∈ live p, ∀ b : Bool, min (avg (pin p d b) f) (avg (pin p d b) g) < v) :
    avg p f = v ∧ avg p g = v ∧ ∃ w ∈ Set.Ioo (0:ℝ) 1, ∀ d ∈ live p, ∀ b,
       linear (avg (pin p d b) f) (avg (pin p d b) g) w = v := by
  classical
  let s : Finset (Die n × Bool) := live p ×ˢ Finset.univ
  let x := fun i : Die n × Bool => avg (pin p i.1 i.2) f-v
  let y := fun i : Die n × Bool => avg (pin p i.1 i.2) g-v
  have hsmall (i : Die n × Bool) (hi : i ∈ s) : min (x i) (y i) < 0 := by
    have h' := hpin i.1 (Finset.mem_product.mp hi).1 i.2
    unfold x y
    rw [min_lt_iff] at h' ⊢
    exact h'.imp sub_neg.mpr sub_neg.mpr
  have hno (i : Die n × Bool) (_ : i ∈ s) (j : Die n × Bool) (_ : j ∈ s) (r : I) :
      min (linear (x i) (x j) r) (linear (y i) (y j) r) ≤ 0 := by
    unfold x y
    rw [sub_linear,sub_linear,min_le_iff]
    exact (min_le_iff.mp (no_mixed_gain p f g v h hp i.1 j.1 i.2 j.2 r)).imp
      sub_nonpos.mpr sub_nonpos.mpr
  obtain ⟨d,hd⟩ := hn
  have hF := (le_min_iff.mp hp).1
  have hG := (le_min_iff.mp hp).2
  have exist : ∃ i ∈ s, 0 < x i := by
    by_contra! hle
    have ha (b : Bool) : avg (pin p d b) f ≤ v :=
      sub_nonpos.mp (hle (d,b) (Finset.mem_product.mpr ⟨hd,Finset.mem_univ _⟩))
    have h1 := hF
    rw [avg_split p d] at h1
    obtain ⟨hf0,hf1⟩ := two_bounds (mem_live.mp hd).1 (mem_live.mp hd).2 (ha false) (ha true) h1
    have hg0 := (min_lt_iff.mp (hpin d hd false)).resolve_left (not_lt.mpr hf0.ge)
    have hg1 := (min_lt_iff.mp (hpin d hd true)).resolve_left (not_lt.mpr hf1.ge)
    rw [avg_split p d g] at hG
    nlinarith only [hG,mul_lt_mul_of_pos_left hg0 (sub_pos.mpr (mem_live.mp hd).2),
      mul_lt_mul_of_pos_left hg1 (mem_live.mp hd).1]
  obtain ⟨w,hw,hs⟩ := supporting_weight s x y hsmall hno exist
  have hle (e : Die n) (he : e ∈ live p) (b : Bool) :
      linear (avg (pin p e b) f) (avg (pin p e b) g) w ≤ v := by
    have ht := hs (e,b) (Finset.mem_product.mpr ⟨he,Finset.mem_univ _⟩)
    unfold x y at ht
    rw [sub_linear] at ht
    exact sub_nonpos.mp ht
  have hge : v ≤ linear (avg p f) (avg p g) w := by
    unfold linear
    linarith only [mul_le_mul_of_nonneg_left hF hw.1.le,
      mul_le_mul_of_nonneg_left hG (sub_nonneg.mpr hw.2.le)]
  have haxis (e : Die n) (he : e ∈ live p) (b : Bool) :
      linear (avg (pin p e b) f) (avg (pin p e b) g) w = v := by
    rw [avg_linear p e f g] at hge
    have ht := two_bounds (mem_live.mp he).1 (mem_live.mp he).2 (hle e he false) (hle e he true) hge
    cases b
    · exact ht.1
    · exact ht.2
  have he : linear (avg p f) (avg p g) w = v := by
    rw [avg_linear p d,haxis d hd false,haxis d hd true]
    ring
  unfold linear at he
  refine ⟨le_antisymm ?_ hF,le_antisymm ?_ hG,w,hw,haxis⟩
  · by_contra! hlt
    linarith only [he,mul_lt_mul_of_pos_left hlt hw.1,
      mul_le_mul_of_nonneg_left hG (sub_nonneg.mpr hw.2.le)]
  · by_contra! hlt
    linarith only [he,mul_lt_mul_of_pos_left hlt (sub_pos.mpr hw.2),
      mul_le_mul_of_nonneg_left hF hw.1.le]

#print axioms active_weight

end
end OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction.Optimality
