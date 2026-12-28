import Away

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {i j : Player} {p : Bias} {t : Tab} {r : ℝ}

def price (r : ℝ) := 1/r^2 - 1
lemma price_nn (hr : r ∈ Set.Ioo (0:ℝ) 1) : 0 ≤ price r := by
  have h0 := hr.1
  unfold price
  rw [sub_nonneg,le_div_iff₀ (by positivity),one_mul]
  exact pow_le_one₀ hr.1.le hr.2.le

lemma price_upper {x y : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    ((r*x+(1-r)*y)/r)^2 ≤ 1 + price r*y := by
  have hp := hr.1
  have hq := sub_pos.mpr hr.2
  have h0 := hx.1
  have h1 := hy.1
  have h2 : r*x+(1-r)*y ≤ r+(1-r)*y := by
    linarith only [mul_le_mul_of_nonneg_left hx.2 hp.le]
  have h3 := pow_le_pow_left₀ (show 0 ≤ r*x+(1-r)*y by positivity) h2 2
  unfold price
  field_simp
  nlinarith only [h3,mul_nonneg (sq_nonneg (1-r)) (mul_nonneg hy.1 (sub_nonneg.mpr hy.2))]

def over (t : Tab) (i j : Player) (b : Bool) (z : Roll) :=
  reply t i (spoke i j) b (!b) z * reply t j (spoke i j) b (!b) z

lemma reply_range (t : Tab) (i j : Player) (b c : Bool) (z : Roll) :
    reply t i (spoke i j) b c z * reply t j (spoke i j) b c z ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (face_range _ _).1 (face_range _ _).1,
    mul_le_one₀ (face_range _ _).2 (face_range _ _).1 (face_range _ _).2⟩

lemma shield_one (hne : i ≠ j) (t : Tab) (p : Bias)
    (hr : (p (spoke i j):ℝ) ∈ Set.Ioo (0:ℝ) 1) (b : Bool) (z : Roll) :
    (block t p b {i,j} z / prob (p (spoke i j)) b)^2 ≤
    1 + price (prob (p (spoke i j)) b)*over t i j b z := by
  have hb : prob (p (spoke i j)) b ∈ Set.Ioo (0:ℝ) 1 := by
    cases b
    · exact ⟨sub_pos.mpr hr.2,sub_lt_self _ hr.1⟩
    · exact hr
  rw [pair_reply hne]
  exact price_upper hb (reply_range t i j b b z) (reply_range t i j b (!b) z)

lemma shield_sq (hne : i ≠ j) (t : Tab) (p : Bias)
    (hr : (p (spoke i j):ℝ) ∈ Set.Ioo (0:ℝ) 1) (z : Roll) :
    (shield t p {i,j} (p (spoke i j)) z)^2 ≤
      1 + price (p (spoke i j))*over t i j true z +
        price (1-(p (spoke i j):ℝ))*over t i j false z := by
  have hx := shield_one hne t p hr true z
  have hy := shield_one hne t p hr false z
  have h1 := mul_nonneg (price_nn hr) (reply_range t i j true (!true) z).1
  have h2 := mul_nonneg (price_nn (show (1-(p (spoke i j):ℝ)) ∈ Set.Ioo (0:ℝ) 1 from
      ⟨sub_pos.mpr hr.2,sub_lt_self _ hr.1⟩)) (reply_range t i j false (!false) z).1
  unfold shield
  rcases max_choice (block t p true {i,j} z / (p (spoke i j):ℝ))
      (block t p false {i,j} z / (1-(p (spoke i j):ℝ))) with hh|hh
  · rw [hh]
    exact hx.trans (le_add_of_nonneg_right h2)
  · rw [hh,add_right_comm]
    exact hy.trans (le_add_of_nonneg_right h1)

lemma shield_ms (hne : i ≠ j) (t : Tab) (p : Bias)
    (hr : (p (spoke i j):ℝ) ∈ Set.Ioo (0:ℝ) 1) :
    ms p (shield t p {i,j} (p (spoke i j))) ≤
      1 + price (p (spoke i j))*(stubborn t p i (spoke i j) true*stubborn t p j (spoke i j) true)
        + price (1-(p (spoke i j):ℝ))*(stubborn t p i (spoke i j) false*stubborn t p j (spoke i j) false) := by
  refine (avg_mono p (shield_sq hne t p hr)).trans_eq ?_
  have he (b : Bool) : avg p (over t i j b) =
      stubborn t p i (spoke i j) b*stubborn t p j (spoke i j) b := reply_product hne t p b (!b)
  rw [avg_add,avg_add,avg_left,avg_left,avg_one,he,he]

lemma price_dec {x y : ℝ} (hx : 0 < x) (hle : x ≤ y) : price y ≤ price x := by
  unfold price
  have h := one_div_le_one_div_of_le (pow_pos hx 2) (pow_le_pow_left₀ hx.le hle 2)
  linarith only [h]

lemma price_constant (hr : r ∈ Set.Icc (1/8:ℝ) (1/2)) :
    4*r*(1-r)*(1+price r*(1/49)) ≤ 15/14 := by
  have h0 : 0 < r := by linarith [hr.1]
  have h1 : 0 ≤ 384*r^3-384*r^2+113*r-8 := by
    linarith only [mul_nonneg (show 0 ≤ 384*(r-1/8) by linarith [hr.1]) (sq_nonneg (r-9/20)),
      sq_nonneg (r-9/20+17/480)]
  unfold price
  field_simp
  linarith only [h1]

lemma price_combine {a b c d : ℝ} (hr : r ∈ Set.Icc (1/8:ℝ) (7/8))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : a+c ≤ 1/7) (h2 : b+d ≤ 1/7) :
    4*r*(1-r)*(1+price r*(a*b)+price (1-r)*(c*d)) ≤ 15/14 := by
  have h0 : 0 < r := by linarith [hr.1]
  have hq : 0 < 1-r := by linarith [hr.2]
  have hm : a*b+c*d ≤ 1/49 := by
    linarith only [mul_le_mul h1 h2 (add_nonneg hb hd) (by norm_num),
      mul_nonneg ha hd,mul_nonneg hb hc]
  rcases le_total r (1-r) with h|h
  · apply le_trans _ (price_constant (r:=r) ⟨hr.1,by linarith⟩)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right (price_dec h0 h) (mul_nonneg hc hd),
      mul_le_mul_of_nonneg_left hm (price_nn ⟨h0,by linarith⟩)]
  · have hu := price_constant (r:=1-r) ⟨by linarith [hr.2],by linarith⟩
    rw [sub_sub_cancel, show 4*(1-r)*r=4*r*(1-r) by ring] at hu
    apply le_trans _ hu
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right (price_dec hq h) (mul_nonneg ha hb),
      mul_le_mul_of_nonneg_left hm (price_nn ⟨hq,by linarith⟩)]

def StrongPair (p : Bias) (t : Tab) (i j : Player) : Prop :=
  i ≠ j ∧ (p (spoke i j):ℝ) ∈ Set.Icc (1/8:ℝ) (7/8) ∧
  stubborn t p i (spoke i j) true + stubborn t p i (spoke i j) false ≤ 1/7 ∧
  stubborn t p j (spoke i j) true + stubborn t p j (spoke i j) false ≤ 1/7

lemma StrongPair.weight (h : StrongPair p t i j) :
    (p (spoke i j):ℝ) ∈ Set.Ioo (0:ℝ) 1 ∧
    wgt t p {i,j} (p (spoke i j)) ≤ 15/14 := by
  have hp : (p (spoke i j):ℝ) ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by linarith [h.2.1.1],by linarith [h.2.1.2]⟩
  refine ⟨hp,?_⟩
  have h0 := hp.1
  have hq := sub_pos.mpr hp.2
  unfold wgt
  refine le_trans (mul_le_mul_of_nonneg_left (shield_ms h.1 t p hp) (by positivity)) ?_
  exact price_combine h.2.1 (stubborn_nonneg _ _ _ _ _) (stubborn_nonneg _ _ _ _ _)
    (stubborn_nonneg _ _ _ _ _) (stubborn_nonneg _ _ _ _ _) h.2.2.1 h.2.2.2

def ThreeStrong (p : Bias) (t : Tab) : Prop :=
  ∃ (s : ThreeAway) (i j k l m n : Player),
    s.last.Nonempty ∧ s.first = {i,j} ∧ s.second = {k,l} ∧ s.third = {m,n} ∧
    StrongPair p t i j ∧ StrongPair p t k l ∧ StrongPair p t m n

theorem three_strong_bound (h : ThreeStrong p t) :
    256 * (headPoly p t * tailPoly p t) ≤ (15/14:ℝ)^3 := by
  obtain ⟨s,i,j,k,l,m,n,hn,h1,h2,h3,hx,hy,hz⟩ := h
  have he := away_product s t p hn hx.weight.1 hy.weight.1 hz.weight.1
  rw [h1,h2,h3] at he
  apply he.trans
  rw [pow_succ,sq]
  exact mul_le_mul (mul_le_mul hx.weight.2 hy.weight.2 (wgt_nn _ _ _ hy.weight.1) (by norm_num))
    hz.weight.2 (wgt_nn _ _ _ hz.weight.1) (by norm_num)

theorem no_three_strong (h : ThreeStrong p t) :
    min (headPoly p t) (tailPoly p t) < Vlo := by
  by_contra! hn
  obtain ⟨hp,hq⟩ := le_min_iff.mp hn
  have hh := mul_le_mul hp hq (show 0 ≤ Vlo by norm_num [Vlo])
    ((show 0 ≤ Vlo by norm_num [Vlo]).trans hp)
  have hs := three_strong_bound h
  have ht : (15/14:ℝ)^3 < 256 * (Vlo * Vlo) := by norm_num [Vlo]
  linarith only [ht,hs,hh]

def Remaining (p : Bias) (t : Tab) (v w : ℝ) : Prop :=
  Survives p t v w ∧ ¬ ThreeStrong p t ∧
    (∀ (s : Split) b, v^2 ≤ colSq t p s.first b * colSq t p s.second b * colSq t p s.third b) ∧
    (∀ (s : ThreeAway), s.last.Nonempty → ∀ x ∈ Set.Ioo (0:ℝ) 1,
      ∀ y ∈ Set.Ioo (0:ℝ) 1, ∀ z ∈ Set.Ioo (0:ℝ) 1,
      256*(v*v) ≤ wgt t p s.first x * wgt t p s.second y * wgt t p s.third z)

theorem Survives.remaining {v w : ℝ} (h : Survives p t v w) : Remaining p t v w := by
  have hh := h.1.1.2.1
  have hu := h.1.1.2.2.1
  refine ⟨h,?_,?_,?_⟩
  · intro hbad
    have ha := three_strong_bound hbad
    rw [hh,hu] at ha
    linarith only [ha,h.2.2.2.2.1]
  · intro s b
    have ha := split_square t p s b
    have h0 : winMass t b p = v := by cases b;exact hu;exact hh
    rwa [h0] at ha
  · intro s hn x hx y hy z hz
    have ha := away_product s t p hn hx hy hz
    rwa [hh,hu] at ha

theorem seven_remaining_iff {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) (he : rootEq r) :
    IsGreatest (groupPairsValues 2) (value 7) ↔
      ∀ (p : Bias) (t : Tab) (v w : ℝ), Remaining p t v w →
        v ≤ r^3 * (2*r^2/(1+r))^2 := by
  rw [seven_obstruction_iff hr he]
  exact ⟨fun h p t v w hh => h p t v w hh.1,fun h p t v w hh => h p t v w hh.remaining⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
