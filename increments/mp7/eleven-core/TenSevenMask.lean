import MaskRows
import SyncConflict

/-! Seven-player wire/merge certificate checker on 10 binary inputs, and
verification of all 18 forced-colour / free-gate cases of the unique
10-edge no-leaf graph (`2223344`). -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenGraph
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Masks (Idx X read expand expand_bit read_and read_neg same read_same pin read_pin
  upward mono_of_upward cut touches cut_sound ind_mono)
open Bundles.Ordered (Tree)
set_option exponentiation.threshold 1100

def tenDeg : Fin 7 → ℕ := ![2, 2, 2, 3, 3, 4, 4]

def tenPos : (i : Fin 7) → Fin (tenDeg i) → Idx
  | 0 => ![0, 1]
  | 1 => ![2, 3]
  | 2 => ![4, 5]
  | 3 => ![2, 6, 7]
  | 4 => ![4, 6, 8]
  | 5 => ![0, 5, 8, 9]
  | 6 => ![1, 3, 7, 9]

def assemble7 (R : Fin 7 → ℕ × ℕ) (b : Bool) : ℕ :=
  let g (i : Fin 7) := if b then expand (tenPos i) (R i).1 else Bundles.Masks.neg (expand (tenPos i) (R i).2)
  g 0 &&& g 1 &&& g 2 &&& g 3 &&& g 4 &&& g 5 &&& g 6

lemma assembly7 (R : Fin 7 → ℕ × ℕ) (b : Bool) (x : X) :
    read (assemble7 R b) x = true ↔
    ∀ i : Fin 7, (if b then (R i).1 else (R i).2).testBit (Bundles.Profile.key (x ∘ tenPos i)) = b := by
  cases b <;> simp only [assemble7, Bool.false_eq_true, ↓reduceIte, read_and, read_neg, expand_bit,
    Bool.and_eq_true, Bool.not_eq_true']
  all_goals
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ i
      fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
    · intro h
      exact ⟨⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩, h 6⟩

inductive Proof7 where
  | wire (c0 c1 c2 c3 c4 c5 c6 : ℕ)
  | merge (i j : Idx) (same lowI highI lowJ highJ : Proof7)

def proper7 (v : Fin 7 → ℕ) : Bool :=
  (List.finRange 10).all fun j =>
    ((List.finRange 7).filter fun i => touches (v i) j).length ≤ 2

def valid7 (v : Fin 7 → ℕ) (H T : ℕ) : Bool :=
  proper7 v && (List.finRange 7).all fun i => cut H T (v i)

def verify7 : Proof7 → ℕ → ℕ → Bool
  | .wire c0 c1 c2 c3 c4 c5 c6, H, T => valid7 ![c0, c1, c2, c3, c4, c5, c6] H T
  | .merge i j s l r u v, H, T =>
    i != j && verify7 s (same i j H) (same i j T) &&
      verify7 l (pin i false H) (pin i false T) && verify7 r (pin i true H) (pin i true T) &&
      verify7 u (pin j false H) (pin j false T) && verify7 v (pin j true H) (pin j true T)

private lemma legal7 {v : Fin 7 → ℕ} (h : proper7 v = true) :
    ∃ u : Idx → Die 7, ∀ j i, touches (v i) j = true → i ∈ (u j).val := by
  have H (j : Idx) : ∃ d : Die 7, ∀ i, touches (v i) j = true → i ∈ d.val := by
    let V : Finset (Fin 7) := Finset.univ.filter fun i => touches (v i) j = true
    have hlen : ((List.finRange 7).filter fun i => touches (v i) j).length ≤ 2 := by
      have h1 := List.all_eq_true.mp h j (List.mem_finRange j)
      simpa using h1
    have hV : V.card ≤ 2 := by
      have hnodup : ((List.finRange 7).filter fun i => touches (v i) j).Nodup :=
        (List.nodup_finRange 7).filter _
      have hto : ((List.finRange 7).filter fun i => touches (v i) j).toFinset = V := by
        ext i; simp [V]
      rw [← hto, List.toFinset_card_of_nodup hnodup]
      exact hlen
    obtain ⟨T, hT, _, hc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ V) hV (by simp)
    exact ⟨⟨T, hc⟩, fun i hi => hT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩
  exact Classical.axiomOfChoice H

private theorem wired7 {H T : ℕ} {v : Fin 7 → ℕ} (h : valid7 v H T = true)
    (hf : Monotone (read H)) :
    Tree 7 Finset.univ (Bundles.ind ∘ read H) (Bundles.ind ∘ read T) := by
  simp only [valid7, Bool.and_eq_true] at h
  obtain ⟨hprop, hcuts⟩ := h
  obtain ⟨u, hu⟩ := legal7 hprop
  have hc (i : Fin 7) : cut H T (v i) = true := List.all_eq_true.mp hcuts i (List.mem_finRange i)
  refine Tree.leaf u ?_ ?_ ?_
  · intro x y hx hy i _
    have hx' : read H x = true := by by_contra hn; simp [Bundles.ind, hn] at hx
    have hy' : read T y = true := by by_contra hn; simp [Bundles.ind, hn] at hy
    obtain ⟨j, hj, hx1, hy1⟩ := cut_sound (hc i) hf x y hx' hy'
    exact ⟨j, hu j i hj, by simp [hx1, hy1]⟩
  · intro x; simp only [Function.comp_apply, Bundles.ind]; split <;> norm_num
  · intro x; simp only [Function.comp_apply, Bundles.ind]; split <;> norm_num

theorem sound7 {H T : ℕ} {P : Proof7} (hc : verify7 P H T = true) (hf : Monotone (read H)) :
    Tree 7 Finset.univ (Bundles.ind ∘ read H) (Bundles.ind ∘ read T) := by
  induction P generalizing H T with
  | wire c0 c1 c2 c3 c4 c5 c6 =>
    rw [verify7] at hc
    exact wired7 hc hf
  | merge i j s l r u v hs hl hr hu hv =>
    simp only [verify7, Bool.and_eq_true, bne_iff_ne] at hc
    obtain ⟨⟨⟨⟨⟨hne, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hc
    refine Tree.step i j hne (ind_mono.comp hf) ?_ ?_ ?_
    · have hh := hs h1 (by rw [read_same]; exact hf.comp (Bundles.Ordered.same_mono _ _))
      rw [read_same, read_same] at hh; exact hh
    · intro b; cases b
      · have hh := hl h2 (by rw [read_pin]; exact hf.comp (Bundles.Ordered.pin_mono _ _))
        rw [read_pin, read_pin] at hh; exact hh
      · have hh := hr h3 (by rw [read_pin]; exact hf.comp (Bundles.Ordered.pin_mono _ _))
        rw [read_pin, read_pin] at hh; exact hh
    · intro b; cases b
      · have hh := hu h4 (by rw [read_pin]; exact hf.comp (Bundles.Ordered.pin_mono _ _))
        rw [read_pin, read_pin] at hh; exact hh
      · have hh := hv h5 (by rw [read_pin]; exact hf.comp (Bundles.Ordered.pin_mono _ _))
        rw [read_pin, read_pin] at hh; exact hh

noncomputable section

theorem ten_mask_impossible {p : Bias} {t : Tab} {w : ℝ}
    (ht : Least p t (value 7) w)
    {e : Idx → Axis} (hinj : Function.Injective e) (hlive : ∀ k, e k ∈ live p)
    {H T : ℕ} {i j : Idx} {P : Proof7}
    (hne : i ≠ j) (hup : upward H = true) (hver : verify7 P (same i j H) (same i j T) = true)
    (hH : ∀ x, Wins t p true x → read H (x ∘ e) = true)
    (hT : ∀ x, Wins t p false x → read T (x ∘ e) = true) : False := by
  obtain ⟨a, hb⟩ := Sync.both ht (hlive i) (hlive j) (hinj.ne hne)
  let p1 : Bias := Function.update p (e i) a
  have hbound (b : Bool) :
      avg p1 (Sync.restricted p t (e i) (e j) b) ≤
      Bundles.avg (p1 ∘ e) (Bundles.ind ∘ read (same i j (if b then H else T))) := by
    rw [← Bundles.image_average e hinj p1]
    apply Bundles.bound p1 (Sync.at_most _ _ _ _ _)
    · intro z; simp only [Function.comp_apply, Bundles.ind]; split_ifs <;> norm_num
    · intro z _ hz
      have hwin : Wins t p b (Sync.join (e i) (e j) z) := Sync.hit.mp hz
      have heq : Bundles.Ordered.equal i j (z ∘ e) = Sync.join (e i) (e j) z ∘ e := by
        funext k
        by_cases hk : k = j
        · subst hk; simp [Bundles.Ordered.equal, Sync.join]
        · simp [Bundles.Ordered.equal, hk, Sync.join, hinj.ne hk]
      simp only [Function.comp_apply, read_same, heq]
      cases b
      · rw [if_neg (by decide), hT _ hwin]; rfl
      · rw [if_pos rfl, hH _ hwin]; rfl
  have hmono : Monotone (read (same i j H)) := by
    rw [read_same]; exact (mono_of_upward hup).comp (Bundles.Ordered.same_mono _ _)
  obtain ⟨q', u', hrunH, hrunT⟩ := Bundles.Ordered.run (sound7 hver hmono) (p1 ∘ e)
  have h1 : value 7 < headPoly q' u' := by
    have hlt := (hb true).trans_le ((hbound true).trans hrunH)
    simpa [SignedPair.col, SignedPair.unanimous, headPoly,
      BinaryReduction.Rigidity.avg, BinaryReduction.face] using hlt
  have h2 : value 7 < tailPoly q' u' := by
    have hlt := (hb false).trans_le ((hbound false).trans hrunT)
    simpa [SignedPair.col, SignedPair.unanimous, tailPoly,
      BinaryReduction.Rigidity.avg, BinaryReduction.face] using hlt
  have hlt : value 7 < min (headPoly q' u') (tailPoly q' u') := lt_min h1 h2
  exact hlt.not_ge ((value_attained 7).2 ⟨(q', u'), rfl⟩)

end

/-! ## The 18 row profiles and certificates for Graph #18 -/

def tipPair (c : Bool) : ℕ × ℕ := if c then (8, 8) else (14, 14)
def deg3Pair (c : Bool) : ℕ × ℕ := if c then (168, 168) else (234, 234)
def deg4Pair (c1 c2 g : Bool) : ℕ × ℕ :=
  match c1, c2, g with
  | true, true, _ => (34944, 34944)
  | true, false, false => (43144, 60620)
  | true, false, true => (43688, 61164)
  | false, true, false => (51336, 60074)
  | false, true, true => (52424, 61162)
  | false, false, _ => (65262, 65262)

def tenRows (a b c g5 g6 : Bool) : Fin 7 → ℕ × ℕ :=
  ![tipPair a, tipPair b, tipPair c, deg3Pair b, deg3Pair c, deg4Pair a c g5, deg4Pair a b g6]

def tenCert (a b c g5 g6 : Bool) : Idx × Idx × Proof7 :=
  match a, b, c, g5, g6 with
  | true, true, true, _, _ =>
      (6, 7, .merge 8 9 (.wire 3 12 48 68 80 266 289) (.wire 3 12 48 68 80 522 545)
        (.wire 16 16 3 12 33 68 74) (.wire 3 12 48 68 272 74 289) (.wire 3 10 12 33 48 68 80))
  | true, true, false, false, _ => (5, 7, .wire 3 3 12 12 48 336 352)
  | true, true, false, true, _  => (0, 8, .wire 1 1 12 48 48 196 650)
  | true, false, true, _, false => (3, 8, .wire 3 3 12 48 48 196 200)
  | true, false, true, _, true  => (1, 7, .wire 2 2 12 12 48 336 801)
  | true, false, false, false, false => (3, 7, .wire 8 8 3 3 48 336 356)
  | true, false, false, false, true  => (0, 3, .wire 1 1 48 134 196 336 546)
  | true, false, false, true, false  => (0, 8, .wire 1 1 12 48 48 196 650)
  | true, false, false, true, true   => (0, 5, .wire 1 1 12 134 336 336 650)
  | false, true, true, false, false  => (0, 5, .wire 1 1 12 134 336 336 650)
  | false, true, true, false, true   => (0, 8, .wire 1 1 12 48 48 196 650)
  | false, true, true, true, false   => (0, 3, .wire 1 1 48 134 196 336 546)
  | false, true, true, true, true    => (3, 7, .wire 8 8 3 3 48 336 356)
  | false, true, false, _, false     => (1, 7, .wire 2 2 12 12 48 336 801)
  | false, true, false, _, true      => (3, 8, .wire 3 3 12 48 48 196 200)
  | false, false, true, false, _     => (0, 8, .wire 1 1 12 48 48 196 650)
  | false, false, true, true, _      => (5, 7, .wire 3 3 12 12 48 336 352)
  | false, false, false, _, _ =>
      (6, 7, .merge 8 9 (.wire 3 12 48 68 80 266 289) (.wire 16 16 3 12 33 68 74)
        (.wire 3 12 48 68 80 522 545) (.wire 3 10 12 33 48 68 80) (.wire 3 12 48 68 272 74 289))

def tenCaseOk (a b c g5 g6 : Bool) : Bool :=
  let R := tenRows a b c g5 g6
  let H := assemble7 R true
  let T := assemble7 R false
  let (i, j, P) := tenCert a b c g5 g6
  (i != j) && upward H && verify7 P (same i j H) (same i j T)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem all_ten_cases_ok :
    ∀ a b c g5 g6 : Bool, tenCaseOk a b c g5 g6 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenGraph
