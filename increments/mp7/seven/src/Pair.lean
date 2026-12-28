import Corners
import Threshold

/-! A two-player deviation may have a non-monotone response. The proof
below uses binary tables and the pinned first-order inequality, including
a spare switch on an originally deterministic die. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t u : Tab} {v w : ℝ} {d e : Axis}

def Outside (d : Axis) (t u : Tab) : Prop := ∀ i ∉ d.val, t i = u i

def switch (t u : Tab) (d : Axis) (a : Bool) : Tab :=
  fun i x => if hi : i ∈ d.val then
    if x ⟨d,hi⟩ = a then u i x else t i x
  else t i x

def Agrees (m n : Tab) (d : Axis) (b : Bool) : Prop :=
  ∀ z : Outcome 7, z d = b → ∀ i, m i (fun j => z j.val) = n i (fun j => z j.val)

lemma switch_on (hu : Outside d t u) (a : Bool) :
    Agrees (switch t u d a) u d a := by
  intro z hz i
  by_cases hi : i ∈ d.val
  · simp [switch,hi,hz]
  · simp [switch,hi,hu i hi]

lemma switch_off (t u : Tab) (d : Axis) {a b : Bool} (hab : b ≠ a) :
    Agrees (switch t u d a) t d b := by
  intro z hz i
  by_cases hi : i ∈ d.val <;> simp [switch,hi,hz,hab]

lemma support_pin_eq {p : Bias} {d : Axis} {b : Bool} {z : Outcome 7}
    (hz : 0 < mass (pin p d b) z) : z d = b := by
  have hh := (support.mp hz) d
  cases b <;> cases hd : z d <;> simp [pin,hd,prob] at hh ⊢

lemma Agrees.pin_scores {t u : Tab} {b : Bool} (h : Agrees t u d b) (p : Bias) :
    headPoly (pin p d b) t = headPoly (pin p d b) u ∧
    tailPoly (pin p d b) t = tailPoly (pin p d b) u := by
  constructor <;> apply Finset.sum_congr rfl <;> intro z _
  · rcases (mass_good (pin p d b) z).eq_or_lt with h0|hp
    · rw [← h0,zero_mul,zero_mul]
    · congr 1
      exact Finset.prod_congr rfl fun i _ =>
        congrArg Subtype.val (h z (support_pin_eq hp) i)
  · rcases (mass_good (pin p d b) z).eq_or_lt with h0|hp
    · rw [← h0,zero_mul,zero_mul]
    · congr 1
      exact Finset.prod_congr rfl fun i _ =>
        congrArg (fun a : I => 1 - (a:ℝ)) (h z (support_pin_eq hp) i)

def FixedAt (u : Tab) (d : Axis) (p : Bias) : Prop :=
  ∀ b, headPoly (pin p d b) u = headPoly p u ∧ tailPoly (pin p d b) u = tailPoly p u

lemma pin_relabel (p : Bias) (d : Axis) (a : Bool)
    (g : Outcome 7 → ℝ) (hg : ∀ x y : Outcome 7, (∀ e ≠ d, x e = y e) → g x = g y) :
    avg (pin p d a) g = avg p g := by
  unfold avg
  rw [← finite_integral _ g,← finite_integral _ g]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun x => hg _ _ ?_
  intro e he
  simp only [bits,pin,Function.update_of_ne he]

def Blind (t : Tab) (d : Axis) : Prop :=
  ∀ x y : Outcome 7, (∀ e ≠ d, x e = y e) →
    ∀ i, t i (fun j => x j.val) = t i (fun j => y j.val)

lemma Blind.fixed (h : Blind u d) (p : Bias) : FixedAt u d p := by
  intro b
  constructor
  · apply pin_relabel p d b (plus u)
    intro x y he
    exact Finset.prod_congr rfl fun i _ => congrArg Subtype.val (h x y he i)
  · apply pin_relabel p d b (minus u)
    intro x y he
    exact Finset.prod_congr rfl fun i _ =>
      congrArg (fun a : I => 1 - (a:ℝ)) (h x y he i)

lemma segment (p : Bias) (d : Axis) (a b : Bool) (hab : b ≠ a) (r : I)
    (hu : Outside d t u) (hf : FixedAt u d p) :
    min (linear (headPoly p u) (headPoly (pin p d b) t) r)
        (linear (tailPoly p u) (tailPoly (pin p d b) t) r) ≤ value 7 := by
  let m := switch t u d a
  let q := Function.update p d (if a then r else flip r)
  have hm : min (avg q (plus m)) (avg q (minus m)) ≤ value 7 :=
    (value_attained 7).2 ⟨(q,m),rfl⟩
  have eq (c : Bool) : pin q d c = pin p d c := by simp [q,pin]
  rw [avg_split q d (plus m),avg_split q d (minus m),eq,eq] at hm
  have ha := (switch_on hu a).pin_scores p
  have hb := (switch_off t u d hab).pin_scores p
  rw [(hf a).1,(hf a).2] at ha
  change headPoly (pin p d a) m = _ ∧ tailPoly (pin p d a) m = _ at ha
  change headPoly (pin p d b) m = _ ∧ tailPoly (pin p d b) m = _ at hb
  change min ((1-(q d:ℝ))*headPoly (pin p d false) m+(q d:ℝ)*headPoly (pin p d true) m)
    ((1-(q d:ℝ))*tailPoly (pin p d false) m+(q d:ℝ)*tailPoly (pin p d true) m) ≤ _ at hm
  cases a <;> cases b <;> try contradiction
  · simp only [q, Function.update_self, Bool.false_eq_true,↓reduceIte,Optimality.flip,ha.1,ha.2,hb.1,hb.2,
      sub_sub_cancel] at hm
    exact hm
  · simp only [q, Function.update_self,↓reduceIte,ha.1,ha.2,hb.1,hb.2] at hm
    unfold linear
    rwa [add_comm,add_comm ((1-(r:ℝ))*tailPoly _ _)] at hm

lemma weighted_of_line {a b x y v w : ℝ} (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (he : linear x y w = v) (hc : (x < v ∧ b < a) ∨ (v < x ∧ a ≤ b))
    (h : ∀ r : I, min (linear a x r) (linear b y r) ≤ v) : linear a b w ≤ v := by
  have hx : 0 < w := hw.1
  have hy : 0 < 1-w := sub_pos.mpr hw.2
  have hz : ∃ r : I, 0 < (r:ℝ) ∧ linear a x r = linear b y r := by
    unfold linear at *
    rcases hc with ⟨hu,hv⟩|⟨hu,hv⟩
    · have hd : x < y := by
        by_contra! hle
        nlinarith only [he,hu,mul_le_mul_of_nonneg_left hle hy.le]
      have hp : 0 < y-x + (a-b) := by linarith
      refine ⟨⟨(y-x)/(y-x+(a-b)), (div_pos (sub_pos.mpr hd) hp).le,
        (div_le_one hp).mpr (by linarith)⟩, div_pos (sub_pos.mpr hd) hp, ?_⟩
      dsimp only
      field_simp
      ring
    · have hd : y < x := by
        by_contra! hle
        nlinarith only [he,hu,mul_le_mul_of_nonneg_left hle hy.le]
      have hp : 0 < x-y + (b-a) := by linarith
      refine ⟨⟨(x-y)/(x-y+(b-a)), (div_pos (sub_pos.mpr hd) hp).le,
        (div_le_one hp).mpr (by linarith)⟩, div_pos (sub_pos.mpr hd) hp, ?_⟩
      dsimp only
      field_simp
      ring
  obtain ⟨r,hr,heq⟩ := hz
  have ha := h r
  rw [heq,min_self] at ha
  have hl : linear (linear a b w) v r ≤ v := by
    rw [← he,show linear (linear a b w) (linear x y w) r =
      linear (linear a x r) (linear b y r) w by unfold linear; ring,heq]
    rw [show linear (linear b y r) (linear b y r) w = linear b y r by unfold linear; ring,he]
    exact ha
  unfold linear at hl ⊢
  apply le_of_mul_le_mul_left _ hr
  linarith

lemma not_live_pin (h : d ∉ live p) : ∃ b : Bool, pin p d b = p := by
  rw [mem_live] at h
  rcases (p d).property.1.eq_or_lt with h0|h0
  · refine ⟨false,?_⟩
    have he : (0:I) = p d := Subtype.ext h0
    simp only [pin,Bool.false_eq_true,↓reduceIte,he,Function.update_eq_self]
  · have h1 := le_antisymm (p d).property.2 (not_lt.mp fun hp => h ⟨h0,hp⟩)
    refine ⟨true,?_⟩
    have he : (1:I) = p d := Subtype.ext h1.symm
    simp only [pin,↓reduceIte,he,Function.update_eq_self]

lemma dormant_segment (ht : headPoly p t = value 7) (ht' : tailPoly p t = value 7)
    (hu : Outside d t u) (hf : FixedAt u d p)
    (hd : d ∉ live p) (he : e ∈ live p) (c : Bool) (r : I) :
    min (linear (headPoly p u) (headPoly (pin p e c) t) r)
        (linear (tailPoly p u) (tailPoly (pin p e c) t) r) ≤ value 7 := by
  have hne : d ≠ e := fun h => hd (h.symm ▸ he)
  obtain ⟨b,hb⟩ := not_live_pin hd
  let a := !b
  have hab : b ≠ a := by cases b <;> decide
  let m := switch t u d a
  have ho := switch_off t u d hab
  have hp := ho.pin_scores p
  rw [hb] at hp
  have heq : pin (pin p e c) d b = pin p e c := by rw [pin_swap p hne.symm,hb]
  have hq := ho.pin_scores (pin p e c)
  rw [heq] at hq
  have ha := (switch_on hu a).pin_scores p
  rw [(hf a).1,(hf a).2] at ha
  have hv : value 7 ≤ min (headPoly p m) (tailPoly p m) := by
    unfold m
    rw [hp.1,hp.2,ht,ht',min_self]
  have hmax (q : Bias) : min (avg q (plus m)) (avg q (minus m)) ≤ value 7 :=
    (value_attained 7).2 ⟨(q,m),rfl⟩
  have hm := no_mixed_gain p (plus m) (minus m) (value 7) hmax hv d e a c r
  change min (linear (headPoly (pin p d a) m) (headPoly (pin p e c) m) r)
        (linear (tailPoly (pin p d a) m) (tailPoly (pin p e c) m) r) ≤ value 7 at hm
  unfold m at hm
  rwa [ha.1,ha.2,hq.1,hq.2] at hm

theorem Least.pair_bound (h : Least p t (value 7) w) (hu : Outside d t u)
    (hf : FixedAt u d p) : dual u w p ≤ value 7 := by
  have hmix : ∃ e ∈ live p, ∀ b, ∀ r : I,
      min (linear (headPoly p u) (headPoly (pin p e b) t) r)
        (linear (tailPoly p u) (tailPoly (pin p e b) t) r) ≤ value 7 := by
    by_cases hd : d ∈ live p
    · exact ⟨d,hd,fun b r => segment p d (!b) b (by cases b <;> decide) r hu hf⟩
    have hl : (live p).Nonempty := by
      by_contra hn
      obtain ⟨z,hz⟩ := pure_law (Finset.not_nonempty_iff_eq_empty.mp hn)
      have hp := h.balancedH
      have hq := h.balancedT
      change avg p (plus t) = value 7 at hp
      change avg p (minus t) = value 7 at hq
      rw [hz] at hp hq
      have hv : 0 < value 7 := (show 0 < Vlo by norm_num [Vlo]).trans lower_numeric
      rcases h.admissible.2 0 (fun d => z d.1) with h0|h0
      · exact (hv.trans_eq hp.symm).ne' (Finset.prod_eq_zero (Finset.mem_univ 0) (by rw [h0]; simp))
      · exact (hv.trans_eq hq.symm).ne' (Finset.prod_eq_zero (Finset.mem_univ 0) (by rw [h0]; simp))
    obtain ⟨e,he⟩ := hl
    exact ⟨e,he,dormant_segment h.balancedH h.balancedT hu hf hd he⟩
  obtain ⟨e,he,hseg⟩ := hmix
  rcases lt_or_ge (tailPoly p u) (headPoly p u) with hg|hg
  · exact weighted_of_line h.weight (h.axis e he false)
      (.inl ⟨(h.sides he).1,hg⟩) (hseg false)
  · exact weighted_of_line h.weight (h.axis e he true)
      (.inr ⟨(h.sides he).2,hg⟩) (hseg true)

def clamped (u : Tab) (d : Axis) (a : Bool) : Tab :=
  fun i x => u i (fun j => if j.val = d then a else x j)

lemma clamped_outside (hu : Outside d t u) (a : Bool) : Outside d t (clamped u d a) := by
  intro i hi
  rw [hu i hi]
  funext x
  unfold clamped
  congr 1
  funext e
  have hne : e.val ≠ d := fun he => hi (he ▸ e.property)
  simp [hne]

lemma clamped_blind (u : Tab) (d : Axis) (a : Bool) : Blind (clamped u d a) d := by
  intro x y h i
  unfold clamped
  congr 1
  funext e
  by_cases h' : e.val = d
  · simp [h']
  · simp [h',h e.val h']

lemma clamped_agrees (u : Tab) (d : Axis) (a : Bool) : Agrees (clamped u d a) u d a := by
  intro z hz i
  unfold clamped
  congr 1
  funext e
  split
  · next he => rw [he,hz]
  · rfl

theorem Least.pair_pin (h : Least p t (value 7) w) (hu : Outside d t u)
    (a : Bool) : dual u w (pin p d a) ≤ value 7 := by
  have hf := (clamped_blind u d a).fixed p
  have hl := h.pair_bound (clamped_outside hu a) hf
  unfold dual at *
  have he := (clamped_agrees u d a).pin_scores p
  rwa [← he.1,← he.2,(hf a).1,(hf a).2]

theorem Least.pair_any (h : Least p t (value 7) w) (hu : Outside d t u)
    {q : Bias} (hrest : ∀ e ≠ d, q e = p e) : dual u w q ≤ value 7 := by
  have hx (b : Bool) : pin q d b = pin p d b := by
    funext e
    by_cases he : e=d
    · subst e; simp [pin]
    · simp [pin,he,hrest e he]
  rw [dual_split q u w d,hx,hx]
  nlinarith only [mul_le_mul_of_nonneg_left (h.pair_pin hu false)
    (sub_nonneg.mpr (q d).property.2),mul_le_mul_of_nonneg_left (h.pair_pin hu true)
      (q d).property.1]

def PairTest (p : Bias) (t : Tab) (v w : ℝ) : Prop :=
  CornerTest p t v w ∧ ∀ (d : Axis) (u : Tab), Outside d t u →
    ∀ q : Bias, (∀ e ≠ d, q e = p e) → dual u w q ≤ v

theorem Least.pair_test (h : Least p t (value 7) w) : PairTest p t (value 7) w :=
  ⟨h.test,fun _ _ hu _ hq => h.pair_any hu hq⟩

theorem seven_pair_iff {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (h : rootEq r) :
    IsGreatest (groupPairsValues 2) (value 7) ↔
      ∀ (p : Bias) (t : Tab) (v w : ℝ), PairTest p t v w →
        v ≤ r^3 * (2*r^2/(1+r))^2 := by
  constructor
  · exact fun hall p t v w hc => (seven_corner_iff hr h).mp hall p t v w hc.1
  · intro hall
    obtain ⟨q,u,w,hq⟩ := least_exists
    apply (seven_iff hr h).mpr
    intro f hf
    exact (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩).trans (hall q u _ w hq.pair_test)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
