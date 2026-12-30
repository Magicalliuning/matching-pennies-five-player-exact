import OrbitMap
import TenTags

/-! All 240 `Aut(K₅) × Z₂` charts for `ten : Layout`, verified purely
structurally from `LabelTen.tenPerms_ok` and `ten_spec` with zero brute-force
`decide` on charts, using a precomputed 4-bit permutation in `applyLocal`. -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (Layout Idx X ten)
open Bundles.Profile (Entry key key_lt key_bit turn twist)

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

private lemma ten_d_eq (i : Fin 5) : ten.d i = 4 := by
  fin_cases i <;> rfl

private def setIf (b : Bool) (w : ℕ) (acc : ℕ) : ℕ :=
  if b then acc ||| (1 <<< w) else acc

private lemma testBit_setIf (b : Bool) (w acc k : ℕ) :
    (setIf b w acc).testBit k = (acc.testBit k || (b && (k == w))) := by
  unfold setIf
  cases b
  · simp
  · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.true_and]
    by_cases hk : k = w
    · subst hk; simp
    · have h1 : (k == w) = false := beq_false_of_ne hk
      rw [h1, Bool.or_false]
      by_cases hle : w ≤ k
      · have hne : k - w ≠ 0 := by omega
        simp [hle, Nat.testBit_one_eq_true_iff_self_eq_zero, hne]
      · simp [hle]

private def findPosAux {d : ℕ} (v : Fin d → Idx) (e : Idx) : List (Fin d) → ℕ
  | [] => 0
  | l :: ls => if v l == e then l.val else findPosAux v e ls

private lemma findPosAux_eq {d : ℕ} {v : Fin d → Idx} {e : Idx} {l₀ : Fin d}
    (hl0 : v l₀ = e) (huniq : ∀ l, v l = e → l = l₀) :
    ∀ ls : List (Fin d), l₀ ∈ ls → findPosAux v e ls = l₀.val
  | [], h => nomatch h
  | l :: ls, h => by
    unfold findPosAux
    by_cases hve : v l = e
    · simp only [hve, beq_self_eq_true, ↓reduceIte]
      exact congrArg Fin.val (huniq l hve)
    · have hbf : (v l == e) = false := beq_false_of_ne hve
      rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd hl0 hve
      · exact findPosAux_eq hl0 huniq ls hmem

private def findPos {d : ℕ} (v : Fin d → Idx) (e : Idx) : ℕ :=
  findPosAux v e (List.finRange d)

private lemma fromBit_eq_testBit_findPos {d : ℕ} {v : Fin d → Idx}
    (hinj : ∀ l₁ l₂, v l₁ = v l₂ → l₁ = l₂) {e : Idx} (hex : ∃ l₀, v l₀ = e) (m : ℕ) :
    fromBit v m e = m.testBit (findPos v e) := by
  obtain ⟨l₀, hl0⟩ := hex
  have hfp : findPos v e = l₀.val :=
    findPosAux_eq hl0 (fun l h => hinj l l₀ (h.trans hl0.symm)) (List.finRange d) (List.mem_finRange l₀)
  rw [hfp]
  apply Bool.eq_iff_iff.mpr
  unfold fromBit
  rw [List.any_eq_true]
  constructor
  · rintro ⟨l, _, hl⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hl
    have hEq : l = l₀ := hinj l l₀ (hl.1.trans hl0.symm)
    rw [← hEq]; exact hl.2
  · intro hm
    exact ⟨l₀, List.mem_finRange l₀, by simp [hl0, hm]⟩

private def fastWord (p0 p1 p2 p3 : ℕ) (b : Bool) (m : ℕ) : ℕ :=
  let w := (if m.testBit p0 then 1 else 0) + (if m.testBit p1 then 2 else 0) +
           (if m.testBit p2 then 4 else 0) + (if m.testBit p3 then 8 else 0)
  if b then 15 - w else w

private lemma key_eq_fastWord {d : ℕ} (hd : d = 4) (g : Fin d → Bool) (b : Bool) :
    key (fun j => turn b (g j)) =
      let w := (if g (Fin.cast hd.symm 0) then 1 else 0) +
               (if g (Fin.cast hd.symm 1) then 2 else 0) +
               (if g (Fin.cast hd.symm 2) then 4 else 0) +
               (if g (Fin.cast hd.symm 3) then 8 else 0)
      if b then 15 - w else w := by
  subst hd
  cases b <;> cases h0 : g 0 <;> cases h1 : g 1 <;> cases h2 : g 2 <;> cases h3 : g 3 <;>
    simp [key, turn, h0, h1, h2, h3]

private lemma fastWord_eq_hword {a : Sym} (ha : Valid ten a) (b : Bool) (i : Fin 5) (m : ℕ) :
    let v := ten.pos (a.perm i)
    let p := fun j : Fin 4 => findPos v (a.reindex (ten.pos i (Fin.cast (ten_d_eq i).symm j)))
    fastWord (p 0) (p 1) (p 2) (p 3) b m = hword ten a b i m := by
  dsimp only
  unfold hword fastWord
  rw [key_eq_fastWord (ten_d_eq i)]
  have hex : ∀ j : Fin (ten.d i), ∃ l₀, ten.pos (a.perm i) l₀ = a.reindex (ten.pos i j) := fun j =>
    ten_spec.2.2.2 _ _ ((ha.2.2.1 _).symm.trans (ten_spec.2.2.1 i j).1)
      ((relabel_incidence ha _ _).mpr (ten_spec.2.2.1 i j).2)
  have hfb : ∀ j : Fin 4,
      fromBit (ten.pos (a.perm i)) m (a.reindex (ten.pos i (Fin.cast (ten_d_eq i).symm j))) =
      m.testBit (findPos (ten.pos (a.perm i)) (a.reindex (ten.pos i (Fin.cast (ten_d_eq i).symm j)))) :=
    fun j => fromBit_eq_testBit_findPos (ten_spec.2.1 (a.perm i)) (hex _) m
  rw [hfb 0, hfb 1, hfb 2, hfb 3]

private lemma key_fromBit_eq {k : Fin 5} {m : ℕ} (hm : m < 16) :
    key (fromBit (ten.pos k) m ∘ ten.pos k) = m := by
  have hd : ten.d k = 4 := ten_d_eq k
  apply Nat.eq_of_testBit_eq
  intro n
  by_cases hn : n < 4
  · let l : Fin (ten.d k) := ⟨n, by omega⟩
    have hkb : (key (fromBit (ten.pos k) m ∘ ten.pos k)).testBit l.val =
        fromBit (ten.pos k) m (ten.pos k l) := key_bit _ l
    change (key (fromBit (ten.pos k) m ∘ ten.pos k)).testBit n = m.testBit n
    rw [show n = l.val from rfl, hkb]
    rw [fromBit_eq_testBit_findPos (ten_spec.2.1 k) ⟨l, rfl⟩ m]
    have hfp : findPos (ten.pos k) (ten.pos k l) = l.val :=
      findPosAux_eq rfl (fun l' h => ten_spec.2.1 k l' l h) (List.finRange _) (List.mem_finRange l)
    rw [hfp]
  · have hklt : key (fromBit (ten.pos k) m ∘ ten.pos k) < 2 ^ n :=
      lt_of_lt_of_le (key_lt _) (Nat.pow_le_pow_right (by omega) (by rw [hd]; omega))
    have hmlt : m < 2 ^ n :=
      lt_of_lt_of_le hm (by exact le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [Nat.testBit_lt_two_pow hklt, Nat.testBit_lt_two_pow hmlt]

private lemma turn_inj (b : Bool) {x y : Bool} (h : turn b x = turn b y) : x = y := by
  cases b <;> cases x <;> cases y <;> simp [turn] at h ⊢

private lemma hword_inj_of_valid {a : Sym} (ha : Valid ten a) (b : Bool) (i : Fin 5)
    {m₁ m₂ : ℕ} (h1 : m₁ < 16) (h2 : m₂ < 16)
    (heq : hword ten a b i m₁ = hword ten a b i m₂) : m₁ = m₂ := by
  let x₁ : X := fromBit (ten.pos (a.perm i)) m₁
  let x₂ : X := fromBit (ten.pos (a.perm i)) m₂
  have hk1 : key (x₁ ∘ ten.pos (a.perm i)) = m₁ := key_fromBit_eq h1
  have hk2 : key (x₂ ∘ ten.pos (a.perm i)) = m₂ := key_fromBit_eq h2
  rw [← hk1, ← hk2, hword_at ten_spec ha b i x₁, hword_at ten_spec ha b i x₂] at heq
  have hcomp : x₁ ∘ ten.pos (a.perm i) = x₂ ∘ ten.pos (a.perm i) := by
    funext l
    let e : Idx := (asPerm a ha).symm (ten.pos (a.perm i) l)
    have hre : a.reindex e = ten.pos (a.perm i) l := (asPerm a ha).apply_symm_apply _
    have hspec := ten_spec.2.2.1 (a.perm i) l
    have hlive : ten.live e = true := by rw [ha.2.2.1 e, hre]; exact hspec.1
    have hinc : i ∈ (wire e).val := by rw [← relabel_incidence ha i e, hre]; exact hspec.2
    obtain ⟨j, hj⟩ := ten_spec.2.2.2 i e hlive hinc
    have hbit := congrArg (fun n => n.testBit j.val) heq
    rw [key_bit, key_bit] at hbit
    simp only [Function.comp_apply, twist, Equiv.coe_fn_mk] at hbit
    have hpe : (asPerm a ha) (ten.pos i j) = ten.pos (a.perm i) l := by
      rw [hj]; exact hre
    rw [hpe] at hbit
    exact turn_inj b hbit
  rw [← hk1, ← hk2, hcomp]

private def mapPairLoop (f : ℕ → ℕ) (u : Entry) (b : Bool) : ℕ → ℕ → ℕ → Entry
  | 0, h, g => (h, g)
  | n + 1, h, g =>
    let w := f n
    let bh := if b then !(u.2.testBit n) else u.1.testBit n
    let bg := if b then !(u.1.testBit n) else u.2.testBit n
    mapPairLoop f u b n (setIf bh w h) (setIf bg w g)

private lemma testBit_mapPairLoop (f : ℕ → ℕ) (u : Entry) (b : Bool) :
    ∀ n h g k,
      ((mapPairLoop f u b n h g).1.testBit k =
        (h.testBit k || (List.range n).any fun m =>
          (if b then !(u.2.testBit m) else u.1.testBit m) && (k == f m))) ∧
      ((mapPairLoop f u b n h g).2.testBit k =
        (g.testBit k || (List.range n).any fun m =>
          (if b then !(u.1.testBit m) else u.2.testBit m) && (k == f m)))
  | 0, h, g, k => by simp [mapPairLoop]
  | n + 1, h, g, k => by
    simp only [mapPairLoop, List.range_succ, List.any_append, List.any_cons, List.any_nil,
      Bool.or_false]
    have ih := testBit_mapPairLoop f u b n
      (setIf (if b then !(u.2.testBit n) else u.1.testBit n) (f n) h)
      (setIf (if b then !(u.1.testBit n) else u.2.testBit n) (f n) g) k
    rw [ih.1, ih.2, testBit_setIf, testBit_setIf]
    constructor <;> cases h.testBit k <;> cases g.testBit k <;>
      cases (if b then !(u.2.testBit n) else u.1.testBit n) <;>
      cases (if b then !(u.1.testBit n) else u.2.testBit n) <;>
      cases (k == f n) <;> simp

def applyLocal (a : Sym) (b : Bool) (i : Fin 5) (u : Entry) : Entry :=
  let v := ten.pos (a.perm i)
  let p := fun j : Fin 4 => findPos v (a.reindex (ten.pos i (Fin.cast (ten_d_eq i).symm j)))
  mapPairLoop (fastWord (p 0) (p 1) (p 2) (p 3) b) u b 16 0 0

private lemma localTest_applyLocal {a : Sym} (ha : Valid ten a) (b : Bool) (i : Fin 5) (u : Entry) :
    localTest ten a b i u (applyLocal a b i u) = true := by
  have hdeg : ten.d (a.perm i) = 4 := ten_d_eq (a.perm i)
  unfold localTest
  rw [hdeg, List.all_eq_true]
  intro m hm
  have hm16 : m < 16 := by simpa using List.mem_range.mp hm
  let v := ten.pos (a.perm i)
  let p := fun j : Fin 4 => findPos v (a.reindex (ten.pos i (Fin.cast (ten_d_eq i).symm j)))
  let f := fastWord (p 0) (p 1) (p 2) (p 3) b
  have hfeq : ∀ n, f n = hword ten a b i n := fun n => fastWord_eq_hword ha b i n
  have htb := testBit_mapPairLoop f u b 16 0 0 (hword ten a b i m)
  have hbit_h : (applyLocal a b i u).1.testBit (hword ten a b i m) =
      if b then !(u.2.testBit m) else u.1.testBit m := by
    change (mapPairLoop f u b 16 0 0).1.testBit (hword ten a b i m) = _
    rw [htb.1, Nat.zero_testBit, Bool.false_or]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    constructor
    · rintro ⟨m', hm', hbm'⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hbm'
      rw [hfeq m'] at hbm'
      have hmeq : m = m' := hword_inj_of_valid ha b i hm16 (List.mem_range.mp hm') hbm'.2
      rw [hmeq]; exact hbm'.1
    · intro hbm
      exact ⟨m, List.mem_range.mpr hm16, by simp [hfeq m, hbm]⟩
  have hbit_g : (applyLocal a b i u).2.testBit (hword ten a b i m) =
      if b then !(u.1.testBit m) else u.2.testBit m := by
    change (mapPairLoop f u b 16 0 0).2.testBit (hword ten a b i m) = _
    rw [htb.2, Nat.zero_testBit, Bool.false_or]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    constructor
    · rintro ⟨m', hm', hbm'⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hbm'
      rw [hfeq m'] at hbm'
      have hmeq : m = m' := hword_inj_of_valid ha b i hm16 (List.mem_range.mp hm') hbm'.2
      rw [hmeq]; exact hbm'.1
    · intro hbm
      exact ⟨m, List.mem_range.mpr hm16, by simp [hfeq m, hbm]⟩
  cases b <;> cases h1 : u.1.testBit m <;> cases h2 : u.2.testBit m <;>
    simp [hbit_h, hbit_g, h1, h2]

def mkTenChart (a : Sym) (b : Bool) : Chart :=
  ⟨a, b, applyLocal a b⟩

theorem goodChart_mkTenChart {a : Sym} (h : isValid ten a = true) (b : Bool) :
    goodChart ten (mkTenChart a b) = true := by
  rw [goodChart, Bool.and_eq_true]
  exact ⟨h, List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun r _ =>
    localTest_applyLocal (from_valid h) b i r⟩

def tenMoves : List Chart :=
  tenPerms.flatMap fun a => [mkTenChart a false, mkTenChart a true]

def tenDefault : Chart := mkTenChart identity false

theorem tenDefault_ok : goodChart ten tenDefault = true :=
  goodChart_mkTenChart (identityCheck ten) false

def tenActions : ℕ → Chart := chartsFrom tenDefault tenMoves

theorem tenActions_ok : Charts ten tenActions := by
  refine charts_ok (List.all_eq_true.mpr fun c hc => ?_) tenDefault_ok
  simp only [tenMoves, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨a, ha, rfl | rfl⟩ := hc
  · exact goodChart_mkTenChart (List.all_eq_true.mp tenPerms_ok a ha) false
  · exact goodChart_mkTenChart (List.all_eq_true.mp tenPerms_ok a ha) true

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
