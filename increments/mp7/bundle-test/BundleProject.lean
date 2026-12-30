import BundleLaw

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles
open BinaryReduction (I)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {S T U V : Finset ι} {H L : Kernel ι} {p : Bias ι} {k : ℕ} {w : ℝ}

def Seen (H : Kernel ι) (S : Finset ι) (x : Roll ι) :=
  ∃ y, 0 < H y ∧ ∀ i ∈ S, y i = x i

open Classical in
def flag (H : Kernel ι) (S : Finset ι) : Kernel ι :=
  fun x => if Seen H S x then 1 else 0

omit [Fintype ι] [DecidableEq ι] in
lemma flag_uses (H : Kernel ι) (S : Finset ι) : Uses S (flag H S) := by
  intro x y h
  have he : Seen H S x ↔ Seen H S y := by
    constructor
    · rintro ⟨z,hz,hu⟩
      exact ⟨z,hz,fun i hi => (hu i hi).trans (h i hi)⟩
    rintro ⟨z,hz,hu⟩
    exact ⟨z,hz,fun i hi => (hu i hi).trans (h i hi).symm⟩
  by_cases hx : Seen H S x
  · simp only [flag,if_pos hx,if_pos (he.mp hx)]
  · simp only [flag,if_neg hx,if_neg (mt he.mpr hx)]

omit [Fintype ι] [DecidableEq ι] in
lemma flag_bit (H : Kernel ι) (S : Finset ι) (z : Roll ι) :
    flag H S z=0 ∨ flag H S z=1 := by
  unfold flag
  split <;> simp

omit [Fintype ι] [DecidableEq ι] in
lemma flag_hit {z : Roll ι} (h : 0<H z) (S : Finset ι) : flag H S z=1 := by
  have hh : Seen H S z := ⟨z,h,fun _ _ => rfl⟩
  simp [flag,hh]

def Separates (H L : Kernel ι) (S T U V : Finset ι) :=
  ∀ z, 0<L z → ¬Seen H S z ∧
    ¬(Seen H T z ∧ Seen H U z) ∧ ¬(Seen H T z ∧ Seen H V z) ∧
    ¬(Seen H U z ∧ Seen H V z)

theorem projected (hs : Split S T U V) (hf : Separates H L S T U V)
    (hH : ∀ z, H z∈Set.Icc (0:ℝ) 1) (hL : ∀ z, L z∈Set.Icc (0:ℝ) 1)
    (p : Bias ι) (a : I) (hw : IsGreatest (groupPairsValues (k+1)) w) :
    min ((a:ℝ)^k*avg p H) ((1-(a:ℝ))^k*avg p L) ≤ w := by
  refine bundle_bound k a hH hL hw hs (flag_uses H S) (flag_uses H T)
    (flag_uses H U) (flag_uses H V) (flag_bit H S) (flag_bit H T)
    (flag_bit H U) (flag_bit H V) ?_ ?_
  · exact fun _ _ h => ⟨flag_hit h _,flag_hit h _,flag_hit h _,flag_hit h _⟩
  intro z _ h
  obtain ⟨ha,hb,hc,hd⟩ := hf z h
  refine ⟨by simp [flag,ha],?_⟩
  by_cases ht : Seen H T z
  · have hu : ¬Seen H U z := fun he => hb ⟨ht,he⟩
    have hv : ¬Seen H V z := fun he => hc ⟨ht,he⟩
    simp [flag,ht,hu,hv]
  by_cases hu : Seen H U z
  · have hv : ¬Seen H V z := fun he => hd ⟨hu,he⟩
    simp [flag,ht,hu,hv]
  simp only [flag,if_neg ht,if_neg hu,zero_add]
  split <;> norm_num

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles
