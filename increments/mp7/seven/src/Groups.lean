import Holders
import Center

/-! Integrating all signals internal to each of three disjoint player
groups. Crossing signals may be used on every edge of the complete graph. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
abbrev Team := Finset Player

def patch (S : Finset Axis) (z y : Roll) : Roll := fun d => if d ∈ S then y d else z d
def patchPerm (S : Finset Axis) : Equiv (Roll × Roll) (Roll × Roll) where
  toFun a := (patch S a.1 a.2,patch S a.2 a.1)
  invFun a := (patch S a.1 a.2,patch S a.2 a.1)
  left_inv := by
    intro a
    ext d <;> simp [patch] <;> split <;> simp_all
  right_inv := by
    intro a
    ext d <;> simp [patch] <;> split <;> simp_all

lemma patch_mass (S : Finset Axis) (p : Bias) (z y : Roll) :
    mass p (patch S z y) * mass p (patch S y z) = mass p z * mass p y := by
  simp only [mass_at,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro d _
  by_cases h : d ∈ S <;> simp [patch,h,mul_comm]

lemma patch_avg (S : Finset Axis) (p : Bias) (f : Kernel) :
    avg p (fun z => avg p (fun y => f (patch S z y))) = avg p f := by
  let g : Roll × Roll → ℝ := fun a => mass p a.1 * mass p a.2 * f a.1
  calc
    _ = ∑ a, g ((patchPerm S) a) := by
      rw [Fintype.sum_prod_type]
      unfold avg
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro y _
      change mass p z * (mass p y * f (patch S z y)) =
        mass p (patch S z y) * mass p (patch S y z) * f (patch S z y)
      rw [patch_mass,mul_assoc]
    _ = ∑ a, g a := Equiv.sum_comp (patchPerm S) g
    _ = avg p f := by
      rw [Fintype.sum_prod_type]
      have hm : ∑ z, mass p z = 1 := by simpa [avg] using avg_one p
      unfold avg
      apply Finset.sum_congr rfl
      intro z _
      dsimp [g]
      rw [← Finset.sum_mul,← Finset.mul_sum,hm,mul_one]

def internal (G : Team) : Finset Axis := Finset.univ.filter fun e => e.val ⊆ G

def raw (t : Tab) (b : Bool) (G : Team) (z : Roll) :=
  ∏ i ∈ G, face b (output t i z)
def block (t : Tab) (p : Bias) (b : Bool) (G : Team) (z : Roll) :=
  avg p (fun y => raw t b G (patch (internal G) z y))

lemma block_range (t : Tab) (p : Bias) (b : Bool) (G : Team) (z : Roll) :
    block t p b G z ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨avg_nonneg (fun _ => Finset.prod_nonneg (fun _ _ => (face_range _ _).1)) _,?_⟩
  apply le_trans _ (avg_one p).le
  unfold block avg
  apply Finset.sum_le_sum
  intro y _
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_one (fun _ _ => (face_range _ _).1)
    (fun _ _ => (face_range _ _).2)) (mass_good p _)

def Sees (G : Team) (f : Kernel) : Prop :=
  ∀ z y, (∀ i ∈ G, ∀ d : Axis, i ∈ d.val → z d = y d) → f z = f y

lemma raw_sees (t : Tab) (b : Bool) (G : Team) : Sees G (raw t b G) := by
  intro z y hy
  refine Finset.prod_congr rfl fun i hi => ?_
  unfold output
  rw [show (fun j : SeenDie 7 i => z j.val) = (fun j => y j.val) from
    funext fun j => hy i hi j.val j.property]

lemma block_sees (t : Tab) (p : Bias) (b : Bool) (G : Team) : Sees G (block t p b G) := by
  intro z y hy
  unfold block
  congr 1
  funext x
  apply raw_sees
  intro i hi d hd
  simp [patch,hy i hi d hd]

lemma Sees.on_patch {G L : Team} {g : Kernel} (hg : Sees L g) (h : Disjoint G L)
    (z y : Roll) : g (patch (internal G) z y) = g z := by
  apply hg
  intro i hi d hd
  have hn : d ∉ internal G := fun hh =>
    Finset.disjoint_left.mp h ((Finset.mem_filter.mp hh).2 hd) hi
  simp [patch,hn]

lemma Sees.omit {G : Team} {f : Kernel} (hf : Sees G f) {d : Axis}
    (hn : Disjoint G d.val) : Ignores f d := by
  intro x y h
  apply hf
  intro i hi e he
  exact h e (by rintro rfl; exact Finset.disjoint_left.mp hn hi he)

lemma dep_groups {F G L : Team} (hFG : Disjoint F G) (hFL : Disjoint F L)
    (hGL : Disjoint G L) {f g l : Kernel}
    (hf : Sees F f) (hg : Sees G g) (hl : Sees L l) : ReadTwo f g l := by
  intro d
  by_cases ha : Disjoint F d.val
  · exact .inl (hf.omit ha)
  by_cases hb : Disjoint G d.val
  · exact .inr (.inl (hg.omit hb))
  refine .inr (.inr (hl.omit ?_))
  obtain ⟨i,hi,hdi⟩ := Finset.not_disjoint_iff.mp ha
  obtain ⟨j,hj,hdj⟩ := Finset.not_disjoint_iff.mp hb
  have hij : i ≠ j := by rintro rfl; exact Finset.disjoint_left.mp hFG hi hj
  have he : d.val = {i,j} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · intro k hk; simp at hk; rcases hk with rfl|rfl <;> assumption
    · rw [d.property];simp [hij]
  rw [he]
  apply Finset.disjoint_left.mpr
  intro k hk hm
  simp at hm
  rcases hm with rfl | rfl
  · exact Finset.disjoint_left.mp hFL hi hk
  · exact Finset.disjoint_left.mp hGL hj hk

lemma block_pull (t : Tab) (p : Bias) (b : Bool) {F G L : Team}
    (hFG : Disjoint F G) (hFL : Disjoint F L) {g l : Kernel}
    (hg : Sees G g) (hl : Sees L l) :
    avg p (fun z => raw t b F z * g z * l z) =
    avg p (fun z => block t p b F z * g z * l z) := by
  rw [← patch_avg (internal F) p (fun z => raw t b F z * g z * l z)]
  congr 1
  funext z
  simp only [hg.on_patch hFG,hl.on_patch hFL]
  unfold block avg
  simp only [Finset.sum_mul,mul_assoc]

structure Split where
  first : Team
  second : Team
  third : Team
  fg : Disjoint first second
  fl : Disjoint first third
  gl : Disjoint second third
  cover : first ∪ second ∪ third = Finset.univ

lemma split_payoff (t : Tab) (p : Bias) (b : Bool) (s : Split) :
    winMass t b p = avg p (fun z => block t p b s.first z *
      block t p b s.second z * block t p b s.third z) := by
  have h0 : win t b = fun z => raw t b s.first z * raw t b s.second z * raw t b s.third z := by
    funext z
    unfold win raw
    rw [← s.cover,Finset.prod_union (Finset.disjoint_union_left.mpr ⟨s.fl,s.gl⟩),
      Finset.prod_union s.fg]
  unfold winMass
  rw [h0,block_pull t p b s.fg s.fl (raw_sees _ _ _) (raw_sees _ _ _)]
  have he (x y z : Kernel) :
      (fun u => x u*y u*z u) = (fun u => y u*x u*z u) := by funext u;ring
  have hu (x y z : Kernel) :
      (fun u => x u*y u*z u) = (fun u => z u*x u*y u) := by funext u;ring
  rw [he,block_pull t p b s.fg.symm s.gl (block_sees _ _ _ _) (raw_sees _ _ _)]
  rw [hu,block_pull t p b s.gl.symm s.fl.symm (block_sees _ _ _ _) (block_sees _ _ _ _)]
  congr 1
  funext z
  ring

def mt (t : Tab) (p : Bias) (b : Bool) (G : Team) :=
  avg p (moment (block t p b G))
def mp (t : Tab) (p : Bias) (b : Bool) (G : Team) :=
  avg p (cube (block t p b G))

lemma mt_nonneg (t : Tab) (p : Bias) (b : Bool) (G : Team) : 0 ≤ mt t p b G :=
  avg_nonneg (fun z => mul_nonneg (block_range t p b G z).1 (Real.sqrt_nonneg _)) p
lemma mp_nonneg (t : Tab) (p : Bias) (b : Bool) (G : Team) : 0 ≤ mp t p b G :=
  avg_nonneg (fun z => pow_nonneg (block_range t p b G z).1 _) p

theorem split_cubic (t : Tab) (p : Bias) (b : Bool) (s : Split) :
    (winMass t b p)^3 ≤ (mt t p b s.first)^2 * mp t p b s.second * mp t p b s.third := by
  rw [split_payoff t p b s]
  apply mixed_holder_core (fun z => (block_range _ _ _ _ z).1)
    (fun z => (block_range _ _ _ _ z).1) (fun z => (block_range _ _ _ _ z).1)
  exact dep_groups s.fg s.fl s.gl (block_sees _ _ _ _) (block_sees _ _ _ _) (block_sees _ _ _ _)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
