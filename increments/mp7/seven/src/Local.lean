import Center
import Curvature

/-! A one-vertex necessary condition involving at most 64 local cylinder
events per colour. The comparison law on the adjacent bits is arbitrary. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p q : Bias} {t : Tab} {i j : Player} {d : Axis} {w : ℝ}

def spoke (i j : Player) : Axis :=
  if h : i ≠ j then ⟨{i,j},by simp [h]⟩
  else ⟨{0,1},by decide⟩

lemma spoke_only (h : i ≠ j) (hi : i ∈ d.val) (hj : j ∈ d.val) : d = spoke i j := by
  apply Subtype.ext
  simp only [spoke,dif_pos h]
  exact (Finset.eq_of_subset_of_card_le (s := {i,j}) (t := d.val)
    (by intro k hk; simp at hk; rcases hk with rfl|rfl <;> assumption)
    (by rw [d.property]; simp [h])).symm

def lamp (d : Axis) (b : Bool) (y : Roll) : ℝ := if y d = b then 1 else 0

lemma lamp_mass (d : Axis) (b : Bool) (p : Bias) : avg p (lamp d b) = prob (p d) b := by
  have pin_lamp (c : Bool) : avg (pin p d c) (lamp d b) = if c=b then 1 else 0 := by
    calc
      _ = avg (pin p d c) (fun _ => 1) * (if c=b then 1 else 0) := by
        unfold avg
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        rcases (mass_good (pin p d c) z).eq_or_lt with hz|hz
        · rw [← hz,zero_mul,zero_mul,zero_mul]
        · simp [lamp,support_pin_eq hz]
      _ = _ := by rw [avg_one,one_mul]
  rw [avg_split p d,pin_lamp,pin_lamp]
  cases b <;> simp [prob]

def response (t : Tab) (i j : Player) (z y : Roll) := output t j (swapIn i z y)

lemma response_cases (ht : Admissible t) (h : i ≠ j) (z : Roll) (b : Bool) :
    (∀ y : Roll, face b (response t i j z y) = 0) ∨
    (∀ y : Roll, face b (response t i j z y) = 1) ∨
    (∀ y : Roll, face b (response t i j z y) = lamp (spoke i j) b y) := by
  have he (y : Roll) :
      response t i j z y = response t i j z (fun _ => y (spoke i j)) := by
    unfold response output
    congr 1
    funext d
    by_cases hd : i ∈ d.val.val
    · simp only [swapIn,if_pos hd]
      rw [spoke_only h hd d.property]
    · simp [swapIn,hd]
  have hm : response t i j z (fun _ => false) ≤ response t i j z (fun _ => true) := by
    apply mono_output ht
    intro e
    by_cases hh : i ∈ e.val <;> simp [swapIn,hh]
  have hl : ∀ c : Bool, response t i j z (fun _ => c) = 0 ∨
      response t i j z (fun _ => c) = 1 := fun c => ht.2 j _
  rcases hl false with h0|h0 <;> rcases hl true with h1|h1
  · cases b
    · right; left; intro y; rw [he]; cases e : y (spoke i j) <;> simp [face,h0,h1]
    · left; intro y; rw [he]; cases e : y (spoke i j) <;> simp [face,h0,h1]
  · right; right
    intro y
    rw [he]
    cases b <;> cases e : y (spoke i j) <;> simp [lamp,e,face,h0,h1]
  · rw [h0,h1] at hm
    exact False.elim (not_le.mpr (show (0:I)<1 by exact zero_lt_one) hm)
  · cases b
    · left; intro y; rw [he]; cases e : y (spoke i j) <;> simp [face,h0,h1]
    · right; left; intro y; rw [he]; cases e : y (spoke i j) <;> simp [face,h0,h1]

def nbrs (i : Player) := Finset.univ.erase i
def event (t : Tab) (i : Player) (b : Bool) (S : Finset Player) (y : Roll) :=
  face b (output t i y) * ∏ j ∈ S, lamp (spoke i j) b y
def cylinder (t : Tab) (p : Bias) (i : Player) (b : Bool) (S : Finset Player) :=
  avg p (event t i b S)
def comparison (q : Bias) (i : Player) (b : Bool) (S : Finset Player) :=
  ∏ j ∈ S, prob (q (spoke i j)) b

def LocalBound (t : Tab) (p q : Bias) (i : Player) (b : Bool) (k : ℝ) : Prop :=
  0 ≤ k ∧ ∀ S ⊆ nbrs i, (cylinder t p i b S)^2 ≤ comparison q i b S * k

lemma LocalBound.center {b : Bool} {k : ℝ} (ht : Admissible t)
    (h : LocalBound t p q i b k) : CenterBound t p q i b k := by
  classical
  refine ⟨h.1,fun z => ?_⟩
  let F := fun j y => face b (response t i j z y)
  have hi (y : Roll) : F i y = face b (output t i y) := by
    unfold F response output
    congr 2
    funext d
    simp [swapIn,d.property]
  by_cases hbad : ∃ j ∈ nbrs i, ∀ y, F j y = 0
  · obtain ⟨j,_,hj⟩ := hbad
    have h0 : centerEvent t p i b z = 0 := by
      unfold centerEvent avg
      apply Finset.sum_eq_zero
      intro y _
      have hwin : win t b (swapIn i z y) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (hj y)
      simp [hwin]
    rw [h0,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (Finset.prod_nonneg (fun _ _ => ((outside_valid t q i b).bound _ z).1)) h.1
  push Not at hbad
  let P (j : Player) := ∀ y, F j y = lamp (spoke i j) b y
  let S := (nbrs i).filter P
  have he (j) (hj : j ∈ nbrs i) (y) :
      F j y = if P j then lamp (spoke i j) b y else 1 := by
    split
    · next hx => exact hx y
    · next hx =>
      rcases response_cases ht (Finset.mem_erase.mp hj).1.symm z b with ha|ha|ha
      · obtain ⟨y',hy⟩ := hbad j hj
        exact False.elim (hy (ha y'))
      · exact ha y
      · exact False.elim (hx ha)
  have hmass : centerEvent t p i b z = cylinder t p i b S := by
    unfold centerEvent cylinder
    congr 1
    funext y
    change (∏ j, F j y) = _
    rw [← Finset.mul_prod_erase _ (fun j => F j y) (Finset.mem_univ i),hi]
    unfold event S
    rw [Finset.prod_filter]
    exact congrArg (fun r => face b (output t i y) * r)
      (Finset.prod_congr rfl fun j hj => he j hj y)
  have hp : (∏ j, outsideWeight t q i b j z) = comparison q i b S := by
    rw [← Finset.mul_prod_erase _ (fun j => outsideWeight t q i b j z) (Finset.mem_univ i),
      show outsideWeight t q i b i z = 1 by simp [outsideWeight],one_mul]
    unfold comparison S
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro j hj
    have hn : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    unfold outsideWeight
    rw [if_neg hn]
    change avg q (F j) = _
    by_cases hh : P j
    · rw [if_pos hh, show F j = lamp (spoke i j) b from funext hh, lamp_mass]
    · rw [if_neg hh, show F j = fun _ => 1 from funext (fun y => by
        rw [he j hj y, if_neg hh]), avg_one]
  rw [hmass,hp]
  exact h.2 S (Finset.filter_subset _ _)

theorem local_product {k l : ℝ} (ht : Admissible t)
    (hh : LocalBound t p q i true k) (hu : LocalBound t p q i false l) :
    4096 * (headPoly p t * tailPoly p t)^2 ≤ k*l :=
  center_both (hh.center ht) (hu.center ht)

def PassesLocal (p : Bias) (t : Tab) : Prop :=
  ∀ (i : Player) (q : Bias) (k l : ℝ), LocalBound t p q i true k →
    LocalBound t p q i false l → 4*k*l > (6191442904430897288 / (10:ℝ)^19)^2

lemma Least.passes (h : Least p t (value 7) w) : PassesLocal p t := by
  intro i q k l hk hl
  have hcut := local_product h.admissible hk hl
  rw [h.balancedH,h.balancedT] at hcut
  have hs := pow_lt_pow_left₀ necessary_product (by norm_num) (by decide : 2 ≠ 0)
  nlinarith only [hs,hcut]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
