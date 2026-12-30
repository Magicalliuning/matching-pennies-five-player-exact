import RowCriterion
import BoxAll

/-! Symmetry of input biases and exchange of the two events. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
open BinaryReduction (I)
open BinaryReduction.Rigidity (prob)
open Cell (Safe)
open Eight (Gate event Bounded allBits good)
noncomputable section

variable {ι : Type}

def turn (b x : Bool) := if b then !x else x
def rev (b : Bool) (a : I) := Box.orient (!b) a

def twist (σ : Equiv.Perm ι) (b : Bool) : Equiv.Perm (Roll ι) where
  toFun x j := turn b (x (σ j))
  invFun y j := turn b (y (σ.symm j))
  left_inv x := by funext j;cases b <;> simp [turn]
  right_inv x := by funext j;cases b <;> simp [turn]

lemma probability (b : Bool) (a : I) (x : Bool) : prob (rev b a) (turn b x)=prob a x := by
  cases b <;> cases x <;> simp [rev,Box.orient,turn,prob]

theorem twist_avg [Fintype ι] [DecidableEq ι] (p : Bias ι) (σ : Equiv.Perm ι) (b : Bool) (F : Kernel ι) :
    avg p (F ∘ twist σ b)=avg (fun i => rev b (p (σ i))) F := by
  unfold avg
  conv_rhs => rw [←Equiv.sum_comp (twist σ b)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : mass (fun i => rev b (p (σ i))) (twist σ b x)=mass p x := by
    unfold mass
    rw [←Equiv.prod_comp σ (fun i => prob (p i) (x i))]
    exact Finset.prod_congr rfl fun _ _ => probability _ _ _
  rw [he]
  rfl

def FromList (L : Layout) (R : Rows) (G : List Gate) (σ : Equiv.Perm (Fin 8)) (b : Bool) :=
  (∀ x, GoodH L R x → allBits G (turn b true) (twist σ b x)=true) ∧
  (∀ y, GoodT L R y → allBits G (turn b false) (twist σ b y)=true)

theorem apply_list {L : Layout} {R : Rows} {G : List Gate} {σ : Equiv.Perm (Fin 8)}
    {b : Bool} (h : FromList L R G σ b) (hc : Bounded G) :
    Safe (flag (GoodH L R)) (flag (GoodT L R)) := by
  intro p k a w hw
  let q : Bias (Fin 8) := fun i => rev b (p (σ i))
  have h1 : avg p (flag (GoodH L R)) ≤ avg q (event G (turn b true)) := by
    unfold q
    rw [←twist_avg]
    exact bound _ (fun x => (flag_range _ x).2) (fun x => (good _ _ _).1)
      (fun x _ hx => if_pos (h.1 x (flag_pos.mp hx)))
  have h2 : avg p (flag (GoodT L R)) ≤ avg q (event G (turn b false)) := by
    unfold q
    rw [←twist_avg]
    exact bound _ (fun x => (flag_range _ x).2) (fun x => (good _ _ _).1)
      (fun x _ hx => if_pos (h.2 x (flag_pos.mp hx)))
  refine (min_le_min (mul_le_mul_of_nonneg_left h1 (pow_nonneg a.property.1 k))
    (mul_le_mul_of_nonneg_left h2 (pow_nonneg (sub_nonneg.mpr a.property.2) k))).trans ?_
  have he := hc q k (rev b a) w hw
  rcases b with _|_
  · exact he
  rw [min_comm]
  simpa [rev,Box.orient,turn] using he

def fetch (j : ℕ) : List Gate := (Eight.extended[j]?).getD Eight.p0

theorem fetch_safe (j : ℕ) : Bounded (fetch j) := by
  unfold fetch
  cases h : Eight.extended[j]? with
  | none => exact Eight.p0_box
  | some g =>
    exact Eight.extended_safe g (List.mem_of_getElem? h)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
