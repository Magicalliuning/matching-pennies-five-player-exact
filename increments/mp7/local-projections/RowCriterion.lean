import RowLaw
import RewireCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
open Cell (Safe)
variable (L : Layout)

def Universal := ∀ F G : Kernel (Fin 8), (∀ x, F x≤1) → (∀ x, G x≤1) →
    Each L.edge (Pos F) (Pos G) → Safe F G

def Test := ∀ R : Rows, Coherent L R → Safe (flag (GoodH L R)) (flag (GoodT L R))

theorem extract {F G : Kernel (Fin 8)} (hf : ∀ x, F x≤1) (hg : ∀ x, G x≤1)
    (ho : Each L.edge (Pos F) (Pos G)) (hu : ¬Safe F G) :
    ∃ R, Coherent L R ∧ (∀ x, Pos F x → GoodH L R x) ∧
      (∀ y, Pos G y → GoodT L R y) := by
  choose R hR hc using fun i => row_choice L.backup ho hf hg hu (L.degree i) (L.seen i)
  exact ⟨R,⟨hR,label (Pos F) (Pos G),fun i => (hc i).data⟩,
    fun x hx i => (hc i).heads x hx,fun y hy i => (hc i).tails y hy⟩

theorem transfer {F G : Kernel (Fin 8)} {H T : Seq 8 → Prop}
    (hf : ∀ x, F x≤1) (hg : ∀ x, G x≤1)
    (hh : ∀ x, Pos F x → H x) (ht : ∀ y, Pos G y → T y)
    (hs : Safe (flag H) (flag T)) : Safe F G := by
  intro p k a w hw
  have h1 : avg p F≤avg p (flag H) :=
    bound p hf (fun x => (flag_range _ x).1) (fun x _ h => if_pos (hh x h))
  have h2 : avg p G≤avg p (flag T) :=
    bound p hg (fun x => (flag_range _ x).1) (fun x _ h => if_pos (ht x h))
  exact (min_le_min (mul_le_mul_of_nonneg_left h1 (pow_nonneg a.property.1 k))
    (mul_le_mul_of_nonneg_left h2 (pow_nonneg (sub_nonneg.mpr a.property.2) k))).trans
      (hs p k a w hw)

theorem criterion : Universal L ↔ Test L := by
  constructor
  · intro h R hr
    exact h _ _ (fun x => (flag_range _ x).2) (fun x => (flag_range _ x).2)
      (oriented_rows L hr)
  intro h F G hf hg ho
  by_contra hu
  obtain ⟨R,hr,h1,h2⟩ := extract L hf hg ho hu
  exact hu (transfer hf hg h1 h2 (h R hr))

def path : Layout where
  edge := ![Eight.edge 0 3 (by decide), Eight.edge 0 4 (by decide), Eight.edge 1 2 (by decide),
    Eight.edge 1 3 (by decide), Eight.edge 1 4 (by decide), Eight.edge 2 3 (by decide),
    Eight.edge 2 4 (by decide), Eight.edge 3 4 (by decide)]
  deg := ![2,3,3,4,4]
  pos := fun i => match i with
    | 0 => ![0,1]
    | 1 => ![2,3,4]
    | 2 => ![2,5,6]
    | 3 => ![0,3,5,7]
    | 4 => ![1,4,6,7]
  backup := by unfold Backup;decide
  degree := by decide
  seen := by unfold Incidence;decide

def matching : Layout where
  edge := ![Eight.edge 0 2 (by decide), Eight.edge 0 3 (by decide), Eight.edge 0 4 (by decide),
    Eight.edge 1 2 (by decide), Eight.edge 1 3 (by decide), Eight.edge 1 4 (by decide),
    Eight.edge 2 4 (by decide), Eight.edge 3 4 (by decide)]
  deg := ![3,3,3,3,4]
  pos := fun i => match i with
    | 0 => ![0,1,2]
    | 1 => ![3,4,5]
    | 2 => ![0,3,6]
    | 3 => ![1,4,7]
    | 4 => ![2,5,6,7]
  backup := by unfold Backup;decide
  degree := by decide
  seen := by unfold Incidence;decide

theorem both : Universal path ∧ Universal matching ↔ Test path ∧ Test matching :=
  and_congr (criterion path) (criterion matching)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
