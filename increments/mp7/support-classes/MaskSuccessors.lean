import MaskClass

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Quotient
open Profile (twist turn)
open Ordered (setBit equal)
variable {ι : Type} [DecidableEq ι] {A B : State ι} {σ : Equiv.Perm ι} {c : Bool}

def freeze (A : State ι) (i : ι) (b : Bool) : State ι where
  active := A.active.erase i
  wins d x := A.wins d (setBit i b x)
  reads d x y h := by
    apply A.reads
    intro k hk
    by_cases he : k=i
    · simp [setBit,he]
    simp only [setBit,Function.update_of_ne he]
    exact h k (Finset.mem_erase.mpr ⟨he,hk⟩)

def glue (A : State ι) (i j : ι) (hi : i∈A.active) (hne : i≠j) : State ι where
  active := A.active.erase j
  wins d x := A.wins d (equal i j x)
  reads d x y h := by
    apply A.reads
    intro k hk
    by_cases he : k=j
    · simpa [equal,he] using h i (Finset.mem_erase.mpr ⟨hne,hi⟩)
    simp only [equal,Function.update_of_ne he]
    exact h k (Finset.mem_erase.mpr ⟨he,hk⟩)

lemma pin_commutes (σ : Equiv.Perm ι) (c : Bool) (i : ι) (b : Bool) (x : Roll ι) :
    twist σ c (setBit (σ i) b x) = setBit i (turn c b) (twist σ c x) := by
  funext k
  by_cases h : k=i
  · simp [twist,setBit,h]
  simp [twist,setBit,h,σ.injective.ne h]

lemma glue_commutes (σ : Equiv.Perm ι) (c : Bool) (i j : ι) (x : Roll ι) :
    twist σ c (equal (σ i) (σ j) x) = equal i j (twist σ c x) := by
  funext k
  by_cases h : k=j
  · simp [twist,equal,h]
  simp [twist,equal,h,σ.injective.ne h]

theorem freeze_refines (h : Refines σ c A B) (i : ι) (b : Bool) :
    Refines σ c (freeze A (σ i) b) (freeze B i (turn c b)) := by
  constructor
  · intro k hk
    obtain ⟨hne,ha⟩ := Finset.mem_erase.mp hk
    exact Finset.mem_erase.mpr ⟨σ.injective.ne hne,h.1 k ha⟩
  intro d x hx
  have hh := h.2 d (setBit (σ i) b x) hx
  rw [pin_commutes] at hh
  exact hh

theorem glue_refines (h : Refines σ c A B) {i j : ι} (hi : i∈B.active) (hne : i≠j) :
    Refines σ c (glue A (σ i) (σ j) (h.1 i hi) (σ.injective.ne hne)) (glue B i j hi hne) := by
  constructor
  · intro k hk
    obtain ⟨hn,ha⟩ := Finset.mem_erase.mp hk
    exact Finset.mem_erase.mpr ⟨σ.injective.ne hn,h.1 k ha⟩
  intro d x hx
  have hh := h.2 d (equal (σ i) (σ j) x) hx
  rw [glue_commutes] at hh
  exact hh

theorem freeze_same (h : Same σ c A B) (i : ι) (b : Bool) :
    Same σ c (freeze A (σ i) b) (freeze B i (turn c b)) := by
  constructor
  · intro k
    simp only [freeze,Finset.mem_erase,h.1 k,ne_eq,σ.injective.eq_iff]
  intro d x
  exact (h.2 d (setBit (σ i) b x)).trans (congrArg _ (pin_commutes σ c i b x))

theorem glue_same (h : Same σ c A B) {i j : ι} (hi : i∈B.active) (hne : i≠j) :
    Same σ c (glue A (σ i) (σ j) ((h.1 i).mp hi) (σ.injective.ne hne))
      (glue B i j hi hne) := by
  constructor
  · intro k
    simp only [glue,Finset.mem_erase,h.1 k,ne_eq,σ.injective.eq_iff]
  intro d x
  exact (h.2 d (equal (σ i) (σ j) x)).trans (congrArg _ (glue_commutes σ c i j x))

theorem five_children (h : Same σ c A B) {i j : ι} (hi : i∈B.active) (hne : i≠j) :
    Same σ c (glue A (σ i) (σ j) ((h.1 i).mp hi) (σ.injective.ne hne))
        (glue B i j hi hne) ∧
      (∀ b, Same σ c (freeze A (σ i) b) (freeze B i (turn c b))) ∧
      (∀ b, Same σ c (freeze A (σ j) b) (freeze B j (turn c b))) :=
  ⟨glue_same h hi hne,freeze_same h i,freeze_same h j⟩

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Quotient
