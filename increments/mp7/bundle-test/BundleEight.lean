import BundleProject

/-! A small explicit certificate language for eight independent inputs.
A gate lists its arguments in order, least significant bit first. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open BinaryReduction (I)

structure Gate where
  inputs : List (Fin 8)
  table : ℕ

def address : List (Fin 8) → Roll (Fin 8) → ℕ
  | [], _ => 0
  | i::l, x => (if x i then 1 else 0)+2*address l x

def Gate.bit (g : Gate) (x : Roll (Fin 8)) := g.table.testBit (address g.inputs x)

def allBits (G : List Gate) (b : Bool) (x : Roll (Fin 8)) :=
  G.all (fun g => g.bit x == b)

structure Witness where
  side : Bool
  pair : Gate
  left : Gate
  mid : Gate
  right : Gate

def Witness.ok (G : List Gate) (v : Witness) (x : Roll (Fin 8)) : Bool :=
  let a := v.pair.bit x
  let b := v.left.bit x
  let c := v.mid.bit x
  let d := v.right.bit x
  (!(allBits G v.side x) || (a && b && c && d)) &&
  (!(allBits G (!v.side) x) || (!a && !(b && c) && !(b && d) && !(c && d)))

def vector (x0 x1 x2 x3 x4 x5 x6 x7 : Bool) : Fin 8 → Bool
  | ⟨0,_⟩ => x0 | ⟨1,_⟩ => x1 | ⟨2,_⟩ => x2 | ⟨3,_⟩ => x3
  | ⟨4,_⟩ => x4 | ⟨5,_⟩ => x5 | ⟨6,_⟩ => x6 | ⟨7,_⟩ => x7

def check (G : List Gate) (v : Witness) :=
  ∀ x0 x1 x2 x3 x4 x5 x6 x7 : Bool, v.ok G (vector x0 x1 x2 x3 x4 x5 x6 x7)=true

def disjoint (v : Witness) : Prop :=
  Disjoint v.pair.inputs.toFinset
    ((v.left.inputs.toFinset ∪ v.mid.inputs.toFinset) ∪ v.right.inputs.toFinset) ∧
  Disjoint (v.left.inputs.toFinset ∪ v.mid.inputs.toFinset) v.right.inputs.toFinset ∧
  Disjoint v.left.inputs.toFinset v.mid.inputs.toFinset

noncomputable section
def event (G : List Gate) (b : Bool) (x : Roll (Fin 8)) : ℝ :=
  if allBits G b x then 1 else 0
def Gate.val (g : Gate) (x : Roll (Fin 8)) : ℝ := if g.bit x then 1 else 0

lemma uses (g : Gate) : Uses g.inputs.toFinset g.val := by
  have he (l : List (Fin 8)) (x y : Roll (Fin 8)) (h : ∀ i∈l.toFinset,x i=y i) :
      address l x=address l y := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have he : x i=y i := h i (by simp)
      have hu : ∀ j∈l.toFinset, x j=y j := by
        intro j hj
        apply h
        simp only [List.toFinset_cons, Finset.mem_insert]
        exact .inr hj
      rw [address,address,he,ih hu]
  intro x y h
  unfold Gate.val Gate.bit
  rw [he _ _ _ h]

lemma isBit (g : Gate) (x : Roll (Fin 8)) : g.val x=0 ∨ g.val x=1 := by
  unfold Gate.val; split <;> simp

lemma good (G : List Gate) (b : Bool) (x : Roll (Fin 8)) : event G b x∈Set.Icc (0:ℝ) 1 := by
  unfold event; split <;> simp

lemma evaluate {G : List Gate} {v : Witness} (hc : check G v) (x : Roll (Fin 8)) :
    v.ok G x=true := by
  have h : vector (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) = x := by
    funext i;fin_cases i <;> rfl
  have hu := hc (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
  rwa [h] at hu

def Bounded (G : List Gate) :=
  ∀ (p : Bias (Fin 8)) (k : ℕ) (a : I) (w : ℝ), IsGreatest (groupPairsValues (k+1)) w →
    min ((a:ℝ)^k*avg p (event G true)) ((1-(a:ℝ))^k*avg p (event G false)) ≤ w

lemma sound {G : List Gate} {v : Witness} (hd : disjoint v) (hc : check G v) : Bounded G := by
  intro p k a w hw
  have hs : Split v.pair.inputs.toFinset v.left.inputs.toFinset
      v.mid.inputs.toFinset v.right.inputs.toFinset := ⟨hd.1,hd.2.1,hd.2.2⟩
  have pos (x : Roll (Fin 8)) (_ : 0<mass p x) (h1 : 0<event G v.side x) :
      v.pair.val x=1 ∧ v.left.val x=1 ∧ v.mid.val x=1 ∧ v.right.val x=1 := by
    have hb : allBits G v.side x=true := by
      by_contra hn
      simp [event,hn] at h1
    have ho := evaluate hc x
    simp only [Witness.ok,Bool.and_eq_true] at ho
    have he := ho.1
    simp only [hb,Bool.not_true,Bool.false_or,Bool.and_eq_true] at he
    simp [Gate.val,he.1.1.1,he.1.1.2,he.1.2,he.2]
  have neg (x : Roll (Fin 8)) (_ : 0<mass p x) (h1 : 0<event G (!v.side) x) :
      v.pair.val x=0 ∧ v.left.val x+v.mid.val x+v.right.val x≤1 := by
    have hb : allBits G (!v.side) x=true := by
      by_contra hn
      simp [event,hn] at h1
    have ho := evaluate hc x
    simp only [Witness.ok,Bool.and_eq_true] at ho
    have he := ho.2
    cases a0 : v.pair.bit x <;> cases b0 : v.left.bit x <;>
      cases c0 : v.mid.bit x <;> cases d0 : v.right.bit x <;>
      (norm_num [Gate.val,a0,b0,c0,d0]; all_goals simp [hb,a0,b0,c0,d0] at he)
  have hh (u : I) := bundle_bound k u (good G v.side) (good G (!v.side)) hw hs
    (uses v.pair) (uses v.left) (uses v.mid) (uses v.right)
    (isBit _) (isBit _) (isBit _) (isBit _) pos neg
  cases he : v.side
  · let b : I := ⟨1-(a:ℝ),sub_nonneg.mpr a.property.2,sub_le_self _ a.property.1⟩
    have hu := hh b
    rw [he,Bool.not_false] at hu
    dsimp only [b] at hu
    rw [sub_sub_cancel,min_comm] at hu
    exact hu
  have hu := hh a
  rwa [he,Bool.not_true] at hu

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
