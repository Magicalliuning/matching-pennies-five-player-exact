import RowProfile
import EightTables

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
open EightEdge7 SevenEdgeWitData
variable {d : ℕ}

def key : {r : ℕ} → Seq r → ℕ
  | 0, _ => 0
  | r+1, z => (if z 0 then 1 else 0) + 2 * key (r:=r) (fun i => z i.succ)

theorem key_lt (z : Seq d) : key z < 2^d := by
  induction d with
  | zero => simp [key]
  | succ d ih =>
    rw [key,pow_succ]
    have := ih (fun i => z i.succ)
    split <;> omega

theorem key_bit (z : Seq d) (i : Fin d) : (key z).testBit i.val = z i := by
  induction d with
  | zero => exact i.elim0
  | succ d ih =>
    rw [key]
    cases i using Fin.cases with
    | zero =>
      change Nat.testBit _ 0 = _
      cases h : z 0 <;> simp [Nat.testBit_zero]
    | succ i =>
      rw [Fin.val_succ,Nat.testBit_succ]
      have he (n : ℕ) : ((if z 0 then 1 else 0) + 2*n) / 2 = n := by split <;> omega
      rw [he]
      exact ih _ i

theorem key_image {u : ℕ} (hu : u<2^d) : ∃ z : Seq d, key z=u := by
  refine ⟨fun i => u.testBit i.val,?_⟩
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j<d
  · exact key_bit _ ⟨j,h⟩
  have hh := Nat.pow_le_pow_right (by decide : 0<2) (le_of_not_gt h)
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (key_lt _) hh),
    Nat.testBit_lt_two_pow (hu.trans_le hh)]

theorem key_step (z : Seq d) (i : Fin d) :
    key (Function.update z i true) = key (Function.update z i false)+2^i.val := by
  induction d with
  | zero => exact i.elim0
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [key,Function.update_self,Fin.val_zero,pow_zero,↓reduceIte,
        Bool.false_eq_true,Function.update_of_ne (Fin.succ_ne_zero _)]
      omega
    | succ i =>
      have he (b : Bool) : (fun j : Fin d => Function.update z i.succ b j.succ) =
          Function.update (fun j => z j.succ) i b := by
        ext j
        by_cases h : j=i
        · simp [h]
        simp [Function.update_of_ne,h]
      rw [key,key,he,he,ih,Fin.val_succ,pow_succ]
      simp only [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
      ring

def Encodes (q : ℕ) (f : Seq d → Bool) := ∀ z, q.testBit (key z)=f z

def pool : ℕ → List ℕ
  | 2 => f2List
  | 3 => f3List
  | 4 => f4List
  | _ => []

lemma pool_lt {m : ℕ} (h : m ∈ pool d) (hd : d=2 ∨ d=3 ∨ d=4) : m < 2^(2^d) := by
  have h1 : (pool d).all (fun q => decide (q < 2^(2^d))) = true := by
    rcases hd with rfl|rfl|rfl <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp h1 m h)

def smallMask : ℕ → ℕ
  | 0 => 21845
  | 1 => 13107
  | 2 => 3855
  | 3 => 255
  | _ => 0

lemma smallMaskBit (i : Fin d) (z : Seq d) (hd : d≤4) :
    (smallMask i.val).testBit (key z)= !(z i) := by
  have test : ∀ r : Fin 16, ∀ j : Fin 4, (smallMask j.val).testBit r.val=
      !(r.val.testBit j.val) := by decide
  have hz : key z<16 := (key_lt z).trans_le (Nat.pow_le_pow_right (by decide : 0<2) hd)
  exact (test ⟨key z,hz⟩ ⟨i.val,i.isLt.trans_le hd⟩).trans (congrArg Bool.not (key_bit z i))

def hasChange (h g : ℕ) (i : ℕ) :=
  let r := (h >>> (2^i)) &&& smallMask i
  (r &&& g) != r

def sharp (d h g : ℕ) := (h &&& g == h) && (List.range d).all (hasChange h g)

lemma sharp_valid {h g : ℕ} {f r : Seq d → Bool} (hf : Encodes h f) (hr : Encodes g r)
    (h0 : h < 2^(2^d)) (hd : d≤4)
    (hfg : ∀ z, f z=true → r z=true) (he : Delta f r) :
    sharp d h g=true := by
  simp only [sharp,Bool.and_eq_true,beq_iff_eq]
  refine ⟨?_,List.all_eq_true.mpr ?_⟩
  · apply Nat.eq_of_testBit_eq
    intro n
    rw [Nat.testBit_and]
    by_cases hu : n<2^d
    · obtain ⟨z,rfl⟩ := key_image hu
      rw [hf,hr]
      cases hz : f z
      · rfl
      rw [hfg z hz]
      rfl
    rw [Nat.testBit_lt_two_pow (h0.trans_le (Nat.pow_le_pow_right
      (by decide : 0<2) (le_of_not_gt hu)))]
    rfl
  intro j hj
  let i : Fin d := ⟨j,List.mem_range.mp hj⟩
  obtain ⟨z,h1,h2⟩ := he i
  change hasChange h g i.val=true
  unfold hasChange
  simp only [bne_iff_ne]
  intro hu
  have hh := congrArg (fun n : ℕ => n.testBit (key (Function.update z i false))) hu
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,smallMaskBit _ _ hd,Function.update_self] at hh
  rw [Nat.add_comm (2^i.val),←key_step,hf,hr,h1,h2] at hh
  exact Bool.false_ne_true hh

def colour (d h g i : ℕ) :=
  (if h.testBit (2^d-1-2^i) then 0 else 1)+(if g.testBit (2^i) then 2 else 0)

lemma key_tags (hd : d=2 ∨ d=3 ∨ d=4) :
    ∀ i : Fin d, key (off i)=2^d-1-2^i.val ∧ key (on i)=2^i.val := by
  rcases hd with rfl|rfl|rfl <;> decide

lemma colour_eq {h g : ℕ} {f r : Seq d → Bool} (hf : Encodes h f) (hr : Encodes g r)
    (hd : d=2 ∨ d=3 ∨ d=4) (i : Fin d) : colour d h g i.val = mark f r i := by
  unfold colour mark
  rw [←(key_tags hd i).1,←(key_tags hd i).2,hf,hr]

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
