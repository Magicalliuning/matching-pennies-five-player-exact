import LabelGuard

/-! A finite certificate for possible label strings. A rejected string
comes with a local empty list, a strictly smaller relabelling, a square,
or two mixed endpoints of a forced edge. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Masks (X Idx Layout Can nine ten)
open Bundles.Profile (Rows turn)

def decode (k : ℕ) : Tags := fun i => (k / 3^i.val) % 3

lemma tag_inverse {z : Tags} (hz : ∀ i,z i<3) : decode (num z)=z := by
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have h3 := hz 3
  have h4 := hz 4
  have h5 := hz 5
  have h6 := hz 6
  have h7 := hz 7
  have h8 := hz 8
  have h9 := hz 9
  funext i
  fin_cases i <;> simp [decode,num] <;> omega

def limit (L : Layout) : ℕ := if L.live 9 then 59049 else 19683

lemma tag_limit {L : Layout} {z : Tags} (hz : ∀ i,z i<3)
    (hd : ∀ i,L.live i=false → z i=0) : num z<limit L := by
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have h3 := hz 3
  have h4 := hz 4
  have h5 := hz 5
  have h6 := hz 6
  have h7 := hz 7
  have h8 := hz 8
  have h9 := hz 9
  have hb (a b m : ℕ) (ha : a<3) (hb : b<m) : a+3*b<3*m := by omega
  have hu (u) (h : z 9<u) : num z<19683*u := by
    have h1' := hb _ _ _ h8 h
    have h2' := hb _ _ _ h7 h1'
    have h3' := hb _ _ _ h6 h2'
    have h4' := hb _ _ _ h5 h3'
    have h5' := hb _ _ _ h4 h4'
    have h6' := hb _ _ _ h3 h5'
    have h7' := hb _ _ _ h2 h6'
    have h8' := hb _ _ _ h1 h7'
    have h9' := hb _ _ _ h0 h8'
    simpa only [←Nat.mul_assoc,num] using h9'
  unfold limit
  split
  · exact hu 3 h9
  next he =>
    have hn := hd 9 (Bool.eq_false_iff.mpr he)
    exact hu 1 (by rw [hn];decide)

def mixedB (z : Tags) (i : Fin 5) (j : Idx) (b : Bool) :=
  (List.finRange 10).any (fun k => decide (i∈(wire k).val) && (j != k) && (z k==col (!b)))

def badB (z : Tags) (j : Idx) (b : Bool) :=
  z j==col b && (List.finRange 5).all (fun i =>
    !decide (i∈(wire j).val) || mixedB z i j b)

lemma not_mixed {z : Tags} (h : Clean z) {j : Idx} {b : Bool} (h0 : badB z j b=true) :
    False := by
  rw [badB,Bool.and_eq_true,beq_iff_eq] at h0
  obtain ⟨i,hi,hn⟩ := h.2 j b h0.1
  have hh := List.all_eq_true.mp h0.2 i (List.mem_finRange _)
  simp only [decide_eq_true hi,Bool.not_true,Bool.false_or] at hh
  obtain ⟨k,_,hk⟩ := List.any_eq_true.mp hh
  simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at hk
  exact hn ⟨k,hk.1.1,hk.1.2,hk.2⟩

def squareB (z : Tags) (q : Quad) (b : Bool) :=
  (z q.a==col b) && (z q.b==col b) && (z q.c==col b) && (z q.d==col b)

theorem not_square {z : Tags} (h : Clean z) {q : Quad} (hs : Square q)
    {b : Bool} (h0 : squareB z q b=true) : False := by
  simp only [squareB,Bool.and_eq_true,beq_iff_eq] at h0
  exact h.1 q hs b ⟨h0.1.1.1,h0.1.1.2,h0.1.2,h0.2⟩

structure Menu (L : Layout) where
  sym : ℕ → Sym
  good : ∀ k, Valid L (sym k)
  square : ℕ → Quad
  loop : ∀ k, Square (square k)

/-- Use a nine-bit witness for rejecting a string. -/
def accept {L : Layout} (M : Menu L) (allowed : ℕ → Bool) (k h : ℕ) :=
  let z := decode k
  if h=0 then allowed k else
  if _h5 : h≤5 then (localOptions L z ⟨h-1,(by omega)⟩).isEmpty else
  if _h25 : h≤25 then badB z ⟨(h-6)/2,(by omega)⟩ (h.testBit 0) else
  if h≤55 then squareB z (M.square ((h-26)/2)) (h.testBit 0) else
  decide (num (image (M.sym ((h-56)/2)) (h.testBit 0) z) < k)

variable {L : Layout}

def OK (L : Layout) (z : Tags) :=
  Canonical L z ∧ Clean z ∧ (∀ i, z i<3) ∧ (∀ i,L.live i=false → z i=0) ∧
    ∃ R, Config L z R ∧ ¬Can L R

lemma sound {M : Menu L} {allowed : ℕ → Bool} {z : Tags} (hz : OK L z)
    {h : ℕ} (ha : accept M allowed (num z) h=true) : allowed (num z)=true := by
  obtain ⟨hc,hs,hd,_,R,hR,_⟩ := hz
  unfold accept at ha
  dsimp only at ha
  rw [tag_inverse hd] at ha
  split at ha
  · exact ha
  split at ha
  · next hi =>
    have hh := hR ⟨h-1,by omega⟩
    rw [List.isEmpty_iff.mp ha] at hh
    contradiction
  split at ha
  · exact (not_mixed hs ha).elim
  split at ha
  · exact (not_square hs (M.loop _) ha).elim
  exact ((hc _ (M.good _) _).not_gt (of_decide_eq_true ha)).elim

def bytes (z : ℕ) (i : ℕ) := (z >>> (9*i)) % 512

def slice {L : Layout} (M : Menu L) (allowed : ℕ → Bool) (lo hi data : ℕ) :=
  (List.range (hi-lo)).all (fun i => accept M allowed (lo+i) (bytes data i))

def Covers (L : Layout) (allowed : ℕ → Bool) (lo hi : ℕ) :=
  ∀ z, OK L z → lo≤num z → num z<hi → allowed (num z)=true

theorem part {M : Menu L} {allowed : ℕ → Bool} {lo hi data : ℕ}
    (h : slice M allowed lo hi data=true) : Covers L allowed lo hi := by
  intro z hz h0 h1
  have hh := List.all_eq_true.mp h (num z-lo) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le h0] at hh
  exact sound hz hh

theorem merge {allowed : ℕ → Bool} {lo mid hi : ℕ}
    (h : Covers L allowed lo mid) (k : Covers L allowed mid hi) : Covers L allowed lo hi := by
  intro z hz h0 h1
  rcases lt_or_ge (num z) mid with h2|h2
  · exact h z hz h0 h2
  exact k z hz h2 h1

theorem chosen {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (D : Frame p r L) (hs : localSpec L) :
    ∃ (U : Frame p r L) (c : Bool), OK L (paint U t c) := by
  obtain ⟨U,c,hc⟩ := choose_orientation D hs t
  obtain ⟨hz,R,hR,hM⟩ := options ht U hs c
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by rw [r.property];decide : 0<r.val.card)
  have hd : Decodes t p r := by
    apply ht.leaf (i:=i)
    intro d hd hdi
    by_contra hn
    exact Finset.disjoint_left.mp (hr.2 d hd (Ne.symm hn)) hi hdi
  exact ⟨U,c,hc,clean_paint ht U c,hz,fun i h => by simp [paint,h],
    R,hR,signed_cannot ht hd hM⟩

theorem restricted {allowed : ℕ → Bool} (h : Covers L allowed 0 (limit L)) {z : Tags}
    (hz : OK L z) : ∃ k, allowed k=true ∧ z=decode k ∧ ∃ R, Config L (decode k) R ∧ ¬Can L R := by
  obtain ⟨R,hR,hc⟩ := hz.2.2.2.2
  exact ⟨num z,h z hz (Nat.zero_le _) (tag_limit hz.2.2.1 hz.2.2.2.1),
    (tag_inverse hz.2.2.1).symm,R,by rwa [tag_inverse hz.2.2.1],hc⟩

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
