import Pivot

/-! Conditional bounds for one player. The only data about a neighbour
seen by the centre are its two possible replies to their common bit.
The comparison probabilities q on the six star coordinates may differ
from the original biases p. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

abbrev Player := Fin 7
variable {p : Bias} {t : Tab} {w : ℝ} {d : Axis}

/-- A form of the conditional Cauchy inequality that avoids square roots.
The function on the left need not be a product. -/
theorem envelope {g : Local 7} (hg : Valid g) (f : Roll → ℝ)
    {k : ℝ} (hk : 0 ≤ k) (h : ∀ z, (f z)^2 ≤ (∏ i, g i z) * k) (p : Bias) :
    (avg p f)^2 ≤ maxSq p g * k := by
  by_cases h0 : live p = ∅
  · obtain ⟨z,hz⟩ := pure_law h0
    unfold maxSq
    simp only [hz]
    exact h z
  obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr h0
  obtain ⟨i,j,hij,heq⟩ := Finset.card_eq_two.mp e.property
  let S := (Finset.univ.erase i).erase j
  let R := (∏ l ∈ S, avg p (g l)) * k
  have hn (l : Player) (q : Bias) : 0 ≤ avg q (g l) :=
    avg_nonneg (fun z => (hg.bound l z).1) q
  have hr : 0 ≤ R := mul_nonneg (Finset.prod_nonneg fun l _ => hn l p) hk
  have separate (q : Bias) (hR : ∀ l ∈ S, avg q (g l) = avg p (g l)) :
      maxSq q g * k = avg q (g i) * avg q (g j) * R := by
    have hj : j ∈ Finset.univ.erase i := by simp [hij.symm]
    have hrest : (∏ l ∈ S, avg p (g l)) = ∏ l ∈ S, avg q (g l) :=
      Finset.prod_congr rfl fun l hl => (hR l hl).symm
    unfold R maxSq
    rw [hrest,← mul_assoc, mul_assoc (avg q (g i))]
    unfold S
    rw [Finset.mul_prod_erase _ (fun l => avg q (g l)) hj,
      Finset.mul_prod_erase _ (fun l => avg q (g l)) (Finset.mem_univ _)]
  have sep (b : Bool) : maxSq (pin p e b) g * k =
      avg (pin p e b) (g i) * avg (pin p e b) (g j) * R := by
    apply separate
    intro l hl
    apply unchanged hg
    rw [heq]
    simp only [S,Finset.mem_erase,Finset.mem_univ,and_true] at hl
    simp [hl.1,hl.2]
  have hh (b : Bool) := envelope hg f hk h (pin p e b)
  simp only [sep] at hh
  have hm := mix (hn i (pin p e false)) (hn j (pin p e false))
    (hn i (pin p e true)) (hn j (pin p e true)) hr
    (mem_live.mp he).1 (sub_pos.mpr (mem_live.mp he).2) (hh false) (hh true)
  rw [avg_split p e f,separate p (fun _ _ => rfl),avg_split p e (g i),avg_split p e (g j)]
  exact hm.1
termination_by (live p).card
decreasing_by exact pin_live he _

def swapIn (i : Player) (z y : Roll) : Roll := fun d => if i ∈ d.val then y d else z d

def starSwap (i : Player) : Equiv (Roll × Roll) (Roll × Roll) where
  toFun a := (swapIn i a.1 a.2,swapIn i a.2 a.1)
  invFun a := (swapIn i a.1 a.2,swapIn i a.2 a.1)
  left_inv := by
    intro a
    ext d <;> simp [swapIn] <;> split <;> simp_all
  right_inv := by
    intro a
    ext d <;> simp [swapIn] <;> split <;> simp_all

lemma mass_swap (i : Player) (p : Bias) (z y : Roll) :
    mass p (swapIn i z y) * mass p (swapIn i y z) = mass p z * mass p y := by
  simp only [mass_at,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro d _
  by_cases h : i ∈ d.val <;> simp [swapIn,h,mul_comm]

lemma avg_swap (i : Player) (p : Bias) (f : Roll → ℝ) :
    avg p (fun z => avg p (fun y => f (swapIn i z y))) = avg p f := by
  let g : Roll × Roll → ℝ := fun a => mass p a.1 * mass p a.2 * f a.1
  calc
    _ = ∑ a, g ((starSwap i) a) := by
      rw [Fintype.sum_prod_type]
      unfold avg
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro y _
      change mass p z * (mass p y * f (swapIn i z y)) =
        mass p (swapIn i z y) * mass p (swapIn i y z) * f (swapIn i z y)
      rw [mass_swap,mul_assoc]
    _ = ∑ a, g a := Equiv.sum_comp (starSwap i) g
    _ = avg p f := by
      rw [Fintype.sum_prod_type]
      have hm : ∑ z, mass p z = 1 := by simpa [avg] using avg_one p
      unfold avg
      apply Finset.sum_congr rfl
      intro z _
      dsimp [g]
      rw [← Finset.sum_mul,← Finset.mul_sum,hm,mul_one]

def outsideWeight (t : Tab) (q : Bias) (i : Player) (b : Bool) : Local 7 :=
  fun j z => if i = j then 1 else avg q (fun y => face b (output t j (swapIn i z y)))

lemma outside_valid (t : Tab) (q : Bias) (i : Player) (b : Bool) :
    Valid (outsideWeight t q i b) := by
  constructor
  · intro j z
    unfold outsideWeight
    split
    · exact ⟨zero_le_one,le_rfl⟩
    · refine ⟨avg_nonneg (fun y => (face_range _ _).1) _,?_⟩
      apply le_trans _ (avg_one q).le
      apply Finset.sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_left (face_range _ _).2 (mass_good _ _)
  · intro j z z' h
    unfold outsideWeight
    split
    · rfl
    · congr 1
      funext y
      unfold output
      congr 2
      funext d
      simp only [swapIn,h d.val d.property]

lemma outside_complement (t : Tab) (q p : Bias) (i j : Player) (h : i ≠ j) :
    avg p (outsideWeight t q i true j) + avg p (outsideWeight t q i false j) = 1 := by
  have h1 : ∀ z, outsideWeight t q i true j z + outsideWeight t q i false j z = 1 := by
    intro z
    simp only [outsideWeight,if_neg h]
    rw [← avg_one q]
    unfold avg
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    simp only [face,Bool.false_eq_true,↓reduceIte]
    ring
  calc
    _ = avg p (fun _ => 1) := by
      unfold avg
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by rw [←mul_add,h1 z]
    _ = 1 := avg_one p

lemma outside_prod (t : Tab) (q p : Bias) (i : Player) :
    maxSq p (outsideWeight t q i true) * maxSq p (outsideWeight t q i false)
      ≤ (1/4:ℝ)^6 := by
  let W (b : Bool) (j : Player) := avg p (outsideWeight t q i b j)
  have hw (b : Bool) : W b i = 1 := by
    have hW : outsideWeight t q i b i = fun _ => 1 := by funext z; simp [outsideWeight]
    unfold W
    rw [hW,avg_one]
  change (∏ j, W true j) * (∏ j, W false j) ≤ _
  rw [← Finset.prod_mul_distrib,
    ← Finset.mul_prod_erase _ (fun j => W true j * W false j) (Finset.mem_univ i),
    hw,hw,one_mul,one_mul]
  have hk : (1/4:ℝ)^6 = ∏ _j ∈ Finset.univ.erase i, (1/4:ℝ) := by
    rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  rw [hk]
  apply Finset.prod_le_prod
  · intro j _
    exact mul_nonneg
      (avg_nonneg (fun z => ((outside_valid _ _ _ true).bound j z).1) _)
      (avg_nonneg (fun z => ((outside_valid _ _ _ false).bound j z).1) _)
  · intro j hj
    have he : W true j + W false j = 1 :=
      outside_complement t q p i j (Finset.mem_erase.mp hj).1.symm
    nlinarith only [sq_nonneg (W true j - W false j),congrArg (fun x : ℝ => x^2) he]

def centerEvent (t : Tab) (p : Bias) (i : Player) (b : Bool) (z : Roll) :=
  avg p (fun y => win t b (swapIn i z y))

def CenterBound (t : Tab) (p q : Bias) (i : Player) (b : Bool) (k : ℝ) : Prop :=
  0 ≤ k ∧ ∀ z, (centerEvent t p i b z)^2 ≤ (∏ j, outsideWeight t q i b j z)*k

lemma center_one {q : Bias} {i : Player} {b : Bool} {k : ℝ} (h : CenterBound t p q i b k) :
    (winMass t b p)^2 ≤ maxSq p (outsideWeight t q i b)*k := by
  have he := envelope (outside_valid t q i b) _ h.1 h.2 p
  unfold winMass
  rw [← avg_swap i p (win t b)]
  exact he

theorem center_both {q : Bias} {i : Player} {k l : ℝ}
    (ha : CenterBound t p q i true k) (hb : CenterBound t p q i false l) :
    4096 * (headPoly p t * tailPoly p t)^2 ≤ k*l := by
  have ht := center_one ha
  have hu := center_one hb
  have hp := outside_prod t q p i
  have h := mul_le_mul ht hu (sq_nonneg _) ((sq_nonneg _).trans ht)
  change 4096 * (winMass t true p * winMass t false p)^2 ≤ _
  rw [mul_mul_mul_comm] at h
  rw [mul_pow]
  nlinarith only [h,mul_le_mul_of_nonneg_right hp (mul_nonneg ha.1 hb.1)]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
