import EightEdgeWitData
import EightEdgeCerts
import EightBits

namespace OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7

open Seven BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel
open CycleFive K3WGM SixEdge OddConnected SevenEdgeK3 SevenEdge5 EightEdgeK3 EightEdgeKron EightEdgeCerts EightEdgeWitData


noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

def lift2_8 (e0 e1 m : ℕ) : ℕ :=
  (List.range 256).foldl (fun acc z =>
    let idx := ((z / 2 ^ e0) &&& 1) + 2 * ((z / 2 ^ e1) &&& 1)
    if m.testBit idx then acc ||| (2 ^ z) else acc) 0

def lift3_8 (e0 e1 e2 m : ℕ) : ℕ :=
  (List.range 256).foldl (fun acc z =>
    let idx := ((z / 2 ^ e0) &&& 1) + 2 * ((z / 2 ^ e1) &&& 1) + 4 * ((z / 2 ^ e2) &&& 1)
    if m.testBit idx then acc ||| (2 ^ z) else acc) 0

def lift4_8 (e0 e1 e2 e3 m : ℕ) : ℕ :=
  (List.range 256).foldl (fun acc z =>
    let idx := ((z / 2 ^ e0) &&& 1) + 2 * ((z / 2 ^ e1) &&& 1) + 4 * ((z / 2 ^ e2) &&& 1) + 8 * ((z / 2 ^ e3) &&& 1)
    if m.testBit idx then acc ||| (2 ^ z) else acc) 0


open SevenEdgeWitData
def isMonoMask (d m : ℕ) : Bool :=
  (List.range (2 ^ d)).all fun x =>
    (List.range d).all fun b =>
      if (x &&& (2 ^ b)) == 0 && m.testBit x then m.testBit (x ||| (2 ^ b)) else true

def isEssMask (d m : ℕ) : Bool :=
  (List.range d).all fun b =>
    (List.range (2 ^ d)).any fun x =>
      (x &&& (2 ^ b)) == 0 && (m.testBit x != m.testBit (x ||| (2 ^ b)))

lemma f2List_complete :
    (List.range 16).all (fun m => if isMonoMask 2 m && isEssMask 2 m then f2List.contains m else true) = true := by
  decide

set_option maxRecDepth 4000 in
lemma mono3List_complete :
    (List.range 256).all (fun m => if isMonoMask 3 m then mono3List.contains m else true) = true := by
  decide

set_option maxRecDepth 4000 in
lemma f3List_complete :
    mono3List.all (fun m => if isEssMask 3 m then f3List.contains m else true) = true := by
  decide

set_option maxRecDepth 4000 in
lemma f4List_complete :
    mono3List.all (fun mLo =>
      mono3List.all fun mHi =>
        if (mLo &&& mHi) == mLo && isEssMask 4 (mLo + 256 * mHi) then
          f4List.contains (mLo + 256 * mHi)
        else true) = true := by
  decide
def mask2Of (f : Bool → Bool → Bool) : ℕ :=
  (if f false false then 1 else 0) + (if f true false then 2 else 0) +
  (if f false true then 4 else 0) + (if f true true then 8 else 0)

def mask3Of (f : Bool → Bool → Bool → Bool) : ℕ :=
  mask2Of (fun x y => f x y false) + 16 * mask2Of (fun x y => f x y true)

def mask4Of (f : Bool → Bool → Bool → Bool → Bool) : ℕ :=
  mask3Of (fun x y z => f x y z false) + 256 * mask3Of (fun x y z => f x y z true)

lemma mask2Of_testBit (f : Bool → Bool → Bool) (x y : Bool) :
    (mask2Of f).testBit ((if x then 1 else 0) + 2 * (if y then 1 else 0)) = f x y := by
  unfold mask2Of
  cases h0 : f false false <;> cases h1 : f true false <;> cases h2 : f false true <;> cases h3 : f true true <;>
    cases x <;> cases y <;> simp only [h0, h1, h2, h3] <;> decide

lemma mask3Of_testBit (f : Bool → Bool → Bool → Bool) (x y z : Bool) :
    (mask3Of f).testBit ((if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0)) = f x y z := by
  unfold mask3Of
  have hlt (g : Bool → Bool → Bool) : mask2Of g < 16 := by
    unfold mask2Of; split_ifs <;> omega
  cases z
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
    rw [show 16 * mask2Of (fun x y => f x y true) = mask2Of (fun x y => f x y true) <<< 4 by rw [Nat.shiftLeft_eq]; ring]
    have hdisj : (mask2Of (fun x y => f x y false) &&& (mask2Of (fun x y => f x y true) <<< 4)) = 0 := by
      apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
      by_cases hk : k < 4
      · simp [show ¬ 4 ≤ k by omega]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hlt _) (Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ k by omega)))]; simp
    rw [nat_add_eq_or hdisj, Nat.testBit_or, Nat.testBit_shiftLeft]
    have hi : (if x then 1 else 0) + 2 * (if y then 1 else 0) < 4 := by cases x <;> cases y <;> decide
    simp only [show ¬ 4 ≤ (if x then 1 else 0) + 2 * (if y then 1 else 0) by omega, decide_false, Bool.false_and, Bool.or_false]
    exact mask2Of_testBit _ x y
  · simp only [↓reduceIte, mul_one]
    rw [show 16 * mask2Of (fun x y => f x y true) = mask2Of (fun x y => f x y true) <<< 4 by rw [Nat.shiftLeft_eq]; ring]
    have hdisj : (mask2Of (fun x y => f x y false) &&& (mask2Of (fun x y => f x y true) <<< 4)) = 0 := by
      apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
      by_cases hk : k < 4
      · simp [show ¬ 4 ≤ k by omega]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hlt _) (Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ k by omega)))]; simp
    rw [nat_add_eq_or hdisj, Nat.testBit_or, Nat.testBit_shiftLeft]
    have hi : 4 ≤ (if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 := by omega
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hlt _) (Nat.pow_le_pow_right (by decide : 0 < 2) hi)),
        Bool.false_or, decide_eq_true hi, Bool.true_and, Nat.add_sub_cancel]
    exact mask2Of_testBit _ x y

lemma mask4Of_testBit (f : Bool → Bool → Bool → Bool → Bool) (x y z w : Bool) :
    (mask4Of f).testBit ((if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0) + 8 * (if w then 1 else 0)) =
      f x y z w := by
  unfold mask4Of
  have hlt (g : Bool → Bool → Bool → Bool) : mask3Of g < 256 := by
    unfold mask3Of mask2Of; split_ifs <;> omega
  have hsh : 256 * mask3Of (fun x y z => f x y z true) = mask3Of (fun x y z => f x y z true) <<< 8 := by
    rw [Nat.shiftLeft_eq]; ring
  have hdisj : (mask3Of (fun x y z => f x y z false) &&& (mask3Of (fun x y z => f x y z true) <<< 8)) = 0 := by
    apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
    by_cases hk : k < 8
    · simp [show ¬ 8 ≤ k by omega]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hlt _) (Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ k by omega)))]; simp
  rw [hsh, nat_add_eq_or hdisj, Nat.testBit_or, Nat.testBit_shiftLeft]
  cases w
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
    have hi : (if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0) < 8 := by
      cases x <;> cases y <;> cases z <;> decide
    simp only [show ¬ 8 ≤ (if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0) by omega,
      decide_false, Bool.false_and, Bool.or_false]
    exact mask3Of_testBit _ x y z
  · simp only [↓reduceIte, mul_one]
    have hi : 8 ≤ (if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0) + 8 := by omega
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hlt _) (Nat.pow_le_pow_right (by decide : 0 < 2) hi)),
        Bool.false_or, decide_eq_true hi, Bool.true_and, Nat.add_sub_cancel]
    exact mask3Of_testBit _ x y z

lemma mask2Of_mem_f2List {f : Bool → Bool → Bool}
    (hm : ∀ x x' y y', (x = true → x' = true) → (y = true → y' = true) → f x y = true → f x' y' = true)
    (he0 : ∃ y, f false y ≠ f true y) (he1 : ∃ x, f x false ≠ f x true) :
    mask2Of f ∈ f2List := by
  have hlt : mask2Of f < 16 := by unfold mask2Of; split_ifs <;> omega
  have hmono : isMonoMask 2 (mask2Of f) = true := by
    unfold isMonoMask; rw [List.all_eq_true]; intro x hx
    rw [List.all_eq_true]; intro b hb
    rw [List.mem_range] at hx hb
    have hx' : x < 4 := by simpa using hx
    have hb' : b < 2 := hb
    split_ifs with hc
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have h1 := mask2Of_testBit f
      interval_cases b <;> interval_cases x
      · exact (show (mask2Of f).testBit 1 = true by
          rw [show (1 : ℕ) = (if true then 1 else 0) + 2 * (if false then 1 else 0) by rfl, h1]
          have h0 := hc.2
          rw [show (0 : ℕ) = (if false then 1 else 0) + 2 * (if false then 1 else 0) by rfl, h1] at h0
          exact hm false true false false (by simp) (by simp) h0)
      · exact absurd hc.1 (by decide)
      · exact (show (mask2Of f).testBit 3 = true by
          rw [show (3 : ℕ) = (if true then 1 else 0) + 2 * (if true then 1 else 0) by rfl, h1]
          have h0 := hc.2
          rw [show (2 : ℕ) = (if false then 1 else 0) + 2 * (if true then 1 else 0) by rfl, h1] at h0
          exact hm false true true true (by simp) (by simp) h0)
      · exact absurd hc.1 (by decide)
      · exact (show (mask2Of f).testBit 2 = true by
          rw [show (2 : ℕ) = (if false then 1 else 0) + 2 * (if true then 1 else 0) by rfl, h1]
          have h0 := hc.2
          rw [show (0 : ℕ) = (if false then 1 else 0) + 2 * (if false then 1 else 0) by rfl, h1] at h0
          exact hm false false false true (by simp) (by simp) h0)
      · exact (show (mask2Of f).testBit 3 = true by
          rw [show (3 : ℕ) = (if true then 1 else 0) + 2 * (if true then 1 else 0) by rfl, h1]
          have h0 := hc.2
          rw [show (1 : ℕ) = (if true then 1 else 0) + 2 * (if false then 1 else 0) by rfl, h1] at h0
          exact hm true true false true (by simp) (by simp) h0)
      · exact absurd hc.1 (by decide)
      · exact absurd hc.1 (by decide)
    · rfl
  have hess : isEssMask 2 (mask2Of f) = true := by
    unfold isEssMask; rw [List.all_eq_true]; intro b hb; rw [List.mem_range] at hb
    rw [List.any_eq_true]
    interval_cases b
    · obtain ⟨y, hy⟩ := he0
      refine ⟨2 * (if y then 1 else 0), List.mem_range.mpr (by cases y <;> decide), ?_⟩
      have h0 : (2 * (if y then 1 else 0)) = (if false then 1 else 0) + 2 * (if y then 1 else 0) := by simp
      have h1 : ((2 * (if y then 1 else 0)) ||| 1) = (if true then 1 else 0) + 2 * (if y then 1 else 0) := by cases y <;> decide
      have ha : ((2 * (if y then 1 else 0)) &&& 1) = 0 := by cases y <;> decide
      simp only [pow_zero, ha, beq_self_eq_true, Bool.true_and, bne_iff_ne]
      rw [h1, mask2Of_testBit, h0, mask2Of_testBit]; exact hy
    · obtain ⟨x, hx⟩ := he1
      refine ⟨if x then 1 else 0, List.mem_range.mpr (by cases x <;> decide), ?_⟩
      have h0 : (if x then 1 else 0) = (if x then 1 else 0) + 2 * (if false then 1 else 0) := by simp
      have h1 : ((if x then 1 else 0) ||| 2) = (if x then 1 else 0) + 2 * (if true then 1 else 0) := by cases x <;> decide
      have ha : ((if x then 1 else 0) &&& 2) = 0 := by cases x <;> decide
      simp only [pow_one, ha, beq_self_eq_true, Bool.true_and, bne_iff_ne]
      rw [h1, mask2Of_testBit, h0, mask2Of_testBit]; exact hx
  have h := List.all_eq_true.mp f2List_complete (mask2Of f) (List.mem_range.mpr hlt)
  simp only [hmono, hess, Bool.and_self, ↓reduceIte, List.contains_iff_mem] at h
  exact h

lemma mask3Of_mem_mono3List {f : Bool → Bool → Bool → Bool}
    (hm : ∀ x x' y y' z z', (x = true → x' = true) → (y = true → y' = true) → (z = true → z' = true) →
      f x y z = true → f x' y' z' = true) :
    mask3Of f ∈ mono3List := by
  have hlt : mask3Of f < 256 := by unfold mask3Of mask2Of; split_ifs <;> omega
  have hmono : isMonoMask 3 (mask3Of f) = true := by
    unfold isMonoMask; rw [List.all_eq_true]; intro x hx; rw [List.all_eq_true]; intro b hb
    rw [List.mem_range] at hx hb
    split_ifs with hc
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hx8 : x < 8 := by simpa using hx
      have hxb8 : (x ||| (2 ^ b)) < 8 := by interval_cases b <;> interval_cases x <;> decide
      have h1 : (mask3Of f).testBit x = f (x.testBit 0) (x.testBit 1) (x.testBit 2) := by
        have hx_eq : x = (if x.testBit 0 then 1 else 0) + 2 * (if x.testBit 1 then 1 else 0) + 4 * (if x.testBit 2 then 1 else 0) := by
          interval_cases x <;> decide
        conv_lhs => rw [hx_eq]
        exact mask3Of_testBit f _ _ _
      have h2 : (mask3Of f).testBit (x ||| (2 ^ b)) =
          f ((x ||| (2 ^ b)).testBit 0) ((x ||| (2 ^ b)).testBit 1) ((x ||| (2 ^ b)).testBit 2) := by
        have hy_eq : (x ||| (2 ^ b)) = (if (x ||| (2 ^ b)).testBit 0 then 1 else 0) +
            2 * (if (x ||| (2 ^ b)).testBit 1 then 1 else 0) + 4 * (if (x ||| (2 ^ b)).testBit 2 then 1 else 0) := by
          interval_cases b <;> interval_cases x <;> decide
        conv_lhs => rw [hy_eq]
        exact mask3Of_testBit f _ _ _
      rw [h1] at hc; rw [h2]
      exact hm _ _ _ _ _ _
        (fun h => by rw [Nat.testBit_or, h]; simp)
        (fun h => by rw [Nat.testBit_or, h]; simp)
        (fun h => by rw [Nat.testBit_or, h]; simp)
        hc.2
    · rfl
  have h := List.all_eq_true.mp mono3List_complete (mask3Of f) (List.mem_range.mpr hlt)
  simp only [hmono, ↓reduceIte, List.contains_iff_mem] at h
  exact h

lemma mask3Of_mem_f3List {f : Bool → Bool → Bool → Bool}
    (hm : ∀ x x' y y' z z', (x = true → x' = true) → (y = true → y' = true) → (z = true → z' = true) →
      f x y z = true → f x' y' z' = true)
    (he0 : ∃ y z, f false y z ≠ f true y z)
    (he1 : ∃ x z, f x false z ≠ f x true z)
    (he2 : ∃ x y, f x y false ≠ f x y true) :
    mask3Of f ∈ f3List := by
  have hm3 := mask3Of_mem_mono3List hm
  have hess : isEssMask 3 (mask3Of f) = true := by
    unfold isEssMask; rw [List.all_eq_true]; intro b hb; rw [List.mem_range] at hb
    rw [List.any_eq_true]
    interval_cases b
    · obtain ⟨y, z, hne⟩ := he0
      let x0 := 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0)
      refine ⟨x0, List.mem_range.mpr (by cases y <;> cases z <;> decide), ?_⟩
      have ha : (x0 &&& (2 ^ 0)) = 0 := by cases y <;> cases z <;> decide
      have h0 : x0 = (if false then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0) := by simp [x0]
      have h1 : (x0 ||| (2 ^ 0)) = (if true then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0) := by
        cases y <;> cases z <;> decide
      simp only [ha, beq_self_eq_true, Bool.true_and, bne_iff_ne]
      rw [h1, h0, mask3Of_testBit, mask3Of_testBit]; exact hne
    · obtain ⟨x, z, hne⟩ := he1
      let x0 := (if x then 1 else 0) + 4 * (if z then 1 else 0)
      refine ⟨x0, List.mem_range.mpr (by cases x <;> cases z <;> decide), ?_⟩
      have ha : (x0 &&& (2 ^ 1)) = 0 := by cases x <;> cases z <;> decide
      have h0 : x0 = (if x then 1 else 0) + 2 * (if false then 1 else 0) + 4 * (if z then 1 else 0) := by simp [x0]
      have h1 : (x0 ||| (2 ^ 1)) = (if x then 1 else 0) + 2 * (if true then 1 else 0) + 4 * (if z then 1 else 0) := by
        cases x <;> cases z <;> decide
      simp only [ha, beq_self_eq_true, Bool.true_and, bne_iff_ne]
      rw [h1, h0, mask3Of_testBit, mask3Of_testBit]; exact hne
    · obtain ⟨x, y, hne⟩ := he2
      let x0 := (if x then 1 else 0) + 2 * (if y then 1 else 0)
      refine ⟨x0, List.mem_range.mpr (by cases x <;> cases y <;> decide), ?_⟩
      have ha : (x0 &&& (2 ^ 2)) = 0 := by cases x <;> cases y <;> decide
      have h0 : x0 = (if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if false then 1 else 0) := by simp [x0]
      have h1 : (x0 ||| (2 ^ 2)) = (if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if true then 1 else 0) := by
        cases x <;> cases y <;> decide
      simp only [ha, beq_self_eq_true, Bool.true_and, bne_iff_ne]
      rw [h1, h0, mask3Of_testBit, mask3Of_testBit]; exact hne
  have h := List.all_eq_true.mp f3List_complete (mask3Of f) hm3
  simp only [hess, ↓reduceIte, List.contains_iff_mem] at h
  exact h

lemma mask4Of_mem_f4List {f : Bool → Bool → Bool → Bool → Bool}
    (hm : ∀ a a' b b' c c' d d', (a = true → a' = true) → (b = true → b' = true) →
      (c = true → c' = true) → (d = true → d' = true) → f a b c d = true → f a' b' c' d' = true)
    (he0 : ∃ b c d, f false b c d ≠ f true b c d)
    (he1 : ∃ a c d, f a false c d ≠ f a true c d)
    (he2 : ∃ a b d, f a b false d ≠ f a b true d)
    (he3 : ∃ a b c, f a b c false ≠ f a b c true) :
    mask4Of f ∈ f4List := by
  let mLo := mask3Of (fun x y z => f x y z false)
  let mHi := mask3Of (fun x y z => f x y z true)
  have hLo : mLo ∈ mono3List := mask3Of_mem_mono3List fun _ _ _ _ _ _ h1 h2 h3 => hm _ _ _ _ _ _ _ _ h1 h2 h3 id
  have hHi : mHi ∈ mono3List := mask3Of_mem_mono3List fun _ _ _ _ _ _ h1 h2 h3 => hm _ _ _ _ _ _ _ _ h1 h2 h3 id
  have hle_and : (mLo &&& mHi) = mLo := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and]
    by_cases hk : k < 8
    · have hk_eq : k = (if k.testBit 0 then 1 else 0) + 2 * (if k.testBit 1 then 1 else 0) + 4 * (if k.testBit 2 then 1 else 0) := by
        interval_cases k <;> decide
      conv_lhs => rw [hk_eq]
      conv_rhs => rw [hk_eq]
      rw [mask3Of_testBit, mask3Of_testBit]
      cases h1 : f (k.testBit 0) (k.testBit 1) (k.testBit 2) false
      · simp
      · rw [hm _ _ _ _ _ _ _ _ id id id (by simp) h1]; simp
    · have hlt : mLo < 256 := by unfold mLo mask3Of mask2Of; split_ifs <;> omega
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ k by omega)))]; simp
  have hess : isEssMask 4 (mask4Of f) = true := by
    unfold isEssMask; rw [List.all_eq_true]; intro b hb; rw [List.mem_range] at hb
    rw [List.any_eq_true]
    interval_cases b
    · obtain ⟨y, z, w, hne⟩ := he0
      let x0 := 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0) + 8 * (if w then 1 else 0)
      refine ⟨x0, List.mem_range.mpr (by cases y <;> cases z <;> cases w <;> decide), ?_⟩
      have ha : (x0 &&& (2 ^ 0)) = 0 := by cases y <;> cases z <;> cases w <;> decide
      have h0 : x0 = (if false then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0) + 8 * (if w then 1 else 0) := by simp [x0]
      have h1 : (x0 ||| (2 ^ 0)) = (if true then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0) + 8 * (if w then 1 else 0) := by
        cases y <;> cases z <;> cases w <;> decide
      simp only [ha, beq_self_eq_true, Bool.true_and, bne_iff_ne]
      rw [h1, h0, mask4Of_testBit, mask4Of_testBit]; exact hne
    · obtain ⟨x, z, w, hne⟩ := he1
      let x0 := (if x then 1 else 0) + 4 * (if z then 1 else 0) + 8 * (if w then 1 else 0)
      refine ⟨x0, List.mem_range.mpr (by cases x <;> cases z <;> cases w <;> decide), ?_⟩
      have ha : (x0 &&& (2 ^ 1)) = 0 := by cases x <;> cases z <;> cases w <;> decide
      have h0 : x0 = (if x then 1 else 0) + 2 * (if false then 1 else 0) + 4 * (if z then 1 else 0) + 8 * (if w then 1 else 0) := by simp [x0]
      have h1 : (x0 ||| (2 ^ 1)) = (if x then 1 else 0) + 2 * (if true then 1 else 0) + 4 * (if z then 1 else 0) + 8 * (if w then 1 else 0) := by
        cases x <;> cases z <;> cases w <;> decide
      simp only [ha, beq_self_eq_true, Bool.true_and, bne_iff_ne]
      rw [h1, h0, mask4Of_testBit, mask4Of_testBit]; exact hne
    · obtain ⟨x, y, w, hne⟩ := he2
      let x0 := (if x then 1 else 0) + 2 * (if y then 1 else 0) + 8 * (if w then 1 else 0)
      refine ⟨x0, List.mem_range.mpr (by cases x <;> cases y <;> cases w <;> decide), ?_⟩
      have ha : (x0 &&& (2 ^ 2)) = 0 := by cases x <;> cases y <;> cases w <;> decide
      have h0 : x0 = (if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if false then 1 else 0) + 8 * (if w then 1 else 0) := by simp [x0]
      have h1 : (x0 ||| (2 ^ 2)) = (if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if true then 1 else 0) + 8 * (if w then 1 else 0) := by
        cases x <;> cases y <;> cases w <;> decide
      simp only [ha, beq_self_eq_true, Bool.true_and, bne_iff_ne]
      rw [h1, h0, mask4Of_testBit, mask4Of_testBit]; exact hne
    · obtain ⟨x, y, z, hne⟩ := he3
      let x0 := (if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0)
      refine ⟨x0, List.mem_range.mpr (by cases x <;> cases y <;> cases z <;> decide), ?_⟩
      have ha : (x0 &&& (2 ^ 3)) = 0 := by cases x <;> cases y <;> cases z <;> decide
      have h0 : x0 = (if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0) + 8 * (if false then 1 else 0) := by simp [x0]
      have h1 : (x0 ||| (2 ^ 3)) = (if x then 1 else 0) + 2 * (if y then 1 else 0) + 4 * (if z then 1 else 0) + 8 * (if true then 1 else 0) := by
        cases x <;> cases y <;> cases z <;> decide
      simp only [ha, beq_self_eq_true, Bool.true_and, bne_iff_ne]
      rw [h1, h0, mask4Of_testBit, mask4Of_testBit]; exact hne
  have h := List.all_eq_true.mp (List.all_eq_true.mp f4List_complete mLo hLo) mHi hHi
  change (if (mLo &&& mHi) == mLo && isEssMask 4 (mask4Of f) then f4List.contains (mask4Of f) else true) = true at h
  simp only [hle_and, beq_self_eq_true, hess, Bool.and_self, ↓reduceIte, List.contains_iff_mem] at h
  exact h

end
end OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7
