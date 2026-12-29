import OMAReductions.R_matching_pennies_pairwise_shared_dice_R1
import Prices

/-!
A three-input obstruction in the binary game for arbitrary team size.
Uses the star inequality, pruning and resampling of @MonMothma1ABY
(Left to Solve #381658). The three biased inputs are independent
and their biases need not be equal.
-/
namespace SharedDice.Universal
open OMA.S_matching_pennies_pairwise_shared_dice OMA.R_matching_pennies_pairwise_shared_dice_R1
open SharedDice.Certificate.Majority Finset
open scoped Classical
noncomputable section

abbrev Bit := Fin 2
def coin (x : ℝ) (b : Bit) := if b=0 then 1-x else x
def pick (b : Bit) (a : ℝ) := if b=1 then a else 1-a
def vote (i j k : Bit) : ℝ := if (i=1 ∧ j=1) ∨ (j=1 ∧ k=1) ∨ (k=1 ∧ i=1) then 1 else 0
def ev {E : Type} [Fintype E] (p : E → ℝ) (f : (E → Bit) → ℝ) :=
  ∑ x, (∏ e, coin (p e) (x e))*f x

abbrev Sel := Bool × Bool × Bool
def score (x y z : ℝ) (a : Sel) :=
  mass3 x y z a.1 a.2.1 a.2.2 / Real.sqrt (denom x y z a.1 a.2.1 a.2.2)
def cap (x y z : ℝ) := univ.sup' univ_nonempty (score x y z)

variable {x y z : ℝ}

lemma flip (h : Mid x) : Mid (1-x) := by constructor <;> linarith only [h.1,h.2]
lemma window (hx : Mid x) : skew x ∈ Set.Ioc (0:ℝ) 1 := by
  unfold skew;constructor <;> linarith only [hx.1,hx.2]
lemma dpos (hx : Mid x) (hy : Mid y) (hz : Mid z) (i j k : Bool) : 0<denom x y z i j k := by
  have h1 := (window hx).1
  have h2 := (window hy).1
  have h3 := (window hz).1
  unfold denom;split_ifs <;> positivity
lemma mpos (hx : Mid x) (hy : Mid y) (hz : Mid z) (i j k : Bool) : 0 ≤ mass3 x y z i j k := by
  have h1 : 0≤x := by linarith only [hx.1]
  have h2 : 0≤y := by linarith only [hy.1]
  have h3 : 0≤z := by linarith only [hz.1]
  have h4 : 0≤1-x := by linarith only [hx.2]
  have h5 : 0≤1-y := by linarith only [hy.2]
  have h6 : 0≤1-z := by linarith only [hz.2]
  unfold mass3; split_ifs <;> positivity

lemma cap_nn (hx : Mid x) (hy : Mid y) (hz : Mid z) : 0≤cap x y z := by
  obtain ⟨a,_,h⟩ := Finset.exists_mem_eq_sup' univ_nonempty (score x y z)
  rw [cap,h]
  exact div_nonneg (mpos hx hy hz _ _ _) (Real.sqrt_nonneg _)

lemma fee (hx : Mid x) (hy : Mid y) (hz : Mid z) (a b c : Bool) :
    mass3 x y z a b c ≤ cap x y z*Real.sqrt (denom x y z a b c) :=
  (div_le_iff₀ (Real.sqrt_pos.mpr (dpos hx hy hz a b c))).mp
    (Finset.le_sup' (score x y z) (mem_univ (a,b,c)))

lemma both (hx : Mid x) (hy : Mid y) (hz : Mid z) :
    2*cap x y z*cap (1-x) (1-y) (1-z)≤615/1000 := by
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup' univ_nonempty (score x y z)
  obtain ⟨b,_,hb⟩ := Finset.exists_mem_eq_sup' univ_nonempty (score (1-x) (1-y) (1-z))
  have h := certificate hx hy hz a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2
  unfold cap
  rw [ha,hb]
  apply le_of_sq_le_sq _ (by norm_num)
  unfold score
  have hd := dpos hx hy hz a.1 a.2.1 a.2.2
  have he := dpos (flip hx) (flip hy) (flip hz) b.1 b.2.1 b.2.2
  rw [mul_pow,mul_pow,div_pow,div_pow,Real.sq_sqrt hd.le,Real.sq_sqrt he.le,
    mul_assoc,div_mul_div_comm,←mul_div_assoc,div_le_iff₀ (mul_pos hd he)]
  linarith only [h]

def take (b : Bit) (a : Sel) (i j k : Bit) : ℝ :=
  if (a.1=true → i=b) ∧ (a.2.1=true → j=b) ∧ (a.2.2=true → k=b)
    then pick b (vote i j k) else 0

set_option maxHeartbeats 1200000 in
lemma eight (x y z : ℝ) (b : Bit) (a : Sel) :
    (∑ i : Bit, ∑ j : Bit, ∑ k : Bit,
      coin x i*coin y j*coin z k*take b a i j k) =
    mass3 (coin x b) (coin y b) (coin z b) a.1 a.2.1 a.2.2 := by
  obtain ⟨i,j,k⟩ := a
  rcases (by decide : ∀ a : Bit, a=0 ∨ a=1) b with rfl|rfl <;>
    cases i <;> cases j <;> cases k <;>
    norm_num [Fin.sum_univ_two,coin,take,vote,pick,mass3] <;> ring_nf
  all_goals simp
end
end SharedDice.Universal
