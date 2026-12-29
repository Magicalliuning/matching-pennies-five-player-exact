import MajorityGate
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Majority
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {p : Bias} {t : Tab} {i j k l : Player} {w : ℝ} {b : Bool} {z : Roll} {S : Team}

def piece (d e f : Axis) (b a c r : Bool) : Kernel :=
  fun z => atoms d e f b b b z+
    (if a then 0 else atoms d e f (!b) b b z)+
    (if c then 0 else atoms d e f b (!b) b z)+
    (if r then 0 else atoms d e f b b (!b) z)

def has (S : Team) (i : Player) : Bool := decide (i∈S)

lemma atoms_nn (d e f : Axis) (a b c : Bool) (z : Roll) : 0≤atoms d e f a b c z :=
  mul_nonneg (mul_nonneg (lamp_range _ _ _).1 (lamp_range _ _ _).1) (lamp_range _ _ _).1

lemma beam_req (hz : 0<beam i b S z) (hj : j∈S) : z (spoke i j)=b := by
  by_contra hn
  exact hz.ne' (Finset.prod_eq_zero hj (by simp [lamp,hn]))

lemma point (T : Triple p i j k l) (H : Least p t (value 7) w)
    (U : Unforced p t i) (hz : 0<mass p z) (b : Bool) (S : Team) :
    event t i b S z≤piece (spoke i j) (spoke i k) (spoke i l)
      b (has S j) (has S k) (has S l) z := by
  have h1 : 0≤piece (spoke i j) (spoke i k) (spoke i l) b (has S j) (has S k) (has S l) z := by
    unfold piece
    split_ifs <;> repeat' first | apply add_nonneg | exact atoms_nn _ _ _ _ _ _ _ | exact le_rfl
  rcases le_or_gt (event t i b S z) 0 with he|he
  · exact he.trans h1
  change 0<person t b i z * beam i b S z at he
  have hp : 0<person t b i z := pos_of_mul_pos_left he (beam_range _ _ _ _).1
  have hb : 0<beam i b S z := pos_of_mul_pos_right he (face_range _ _).1
  have hm := majority T H U hz hp
  refine (show event t i b S z≤1 from mul_le_one₀ (face_range _ _).2
    (beam_range _ _ _ _).1 (beam_range _ _ _ _).2).trans ?_
  have hj (hn : z (spoke i j)≠b) : j∉S := fun h => hn (beam_req hb h)
  have hk (hn : z (spoke i k)≠b) : k∉S := fun h => hn (beam_req hb h)
  have hl (hn : z (spoke i l)≠b) : l∉S := fun h => hn (beam_req hb h)
  have inv {a : Bool} (h : a≠b) : a=(!b) := by cases a <;> cases b <;> simp at h ⊢
  by_cases hj' : z (spoke i j)=b
  · by_cases hk' : z (spoke i k)=b
    · by_cases hl' : z (spoke i l)=b
      · simp [piece,atoms,lamp,hj',hk',hl']
      simp [piece,atoms,lamp,hj',hk',inv hl',has,hl hl']
    have hl' := hm.2.2.resolve_left hk'
    simp [piece,atoms,lamp,hj',hl',inv hk',has,hk hk']
  have hk' := hm.1.resolve_left hj'
  have hl' := hm.2.1.resolve_left hj'
  simp [piece,atoms,lamp,hk',hl',inv hj',has,hj hj']

lemma unroll {d e f : Axis} (h1 : d≠e) (h2 : d≠f) (h3 : e≠f)
    (p : Bias) (b a c r : Bool) :
    avg p (piece d e f b a c r)=mass3 (prob (p d) b) (prob (p e) b) (prob (p f) b) a c r := by
  unfold piece
  cases a <;> cases c <;> cases r <;>
    simp only [mass3,Bool.false_eq_true,↓reduceIte,avg_add,avg_const,
      atoms_mean h1 h2 h3,inv_prob] <;> ring

lemma Triple.cylinder_le (T : Triple p i j k l) (H : Least p t (value 7) w)
    (U : Unforced p t i) (b : Bool) (S : Team) :
    cylinder t p i b S≤mass3 (prob (p (spoke i j)) b) (prob (p (spoke i k)) b)
      (prob (p (spoke i l)) b) (has S j) (has S k) (has S l) := by
  have hj : j∈nbrs i := by simp [nbrs,T.first.1.symm]
  have hk : k∈nbrs i := by simp [nbrs,T.second.1.symm]
  have hl : l∈nbrs i := by simp [nbrs,T.third.1.symm]
  rw [←unroll (fun h => T.jk (spoke_unique hj hk h)) (fun h => T.jl (spoke_unique hj hl h))
    (fun h => T.kl (spoke_unique hk hl h))]
  unfold cylinder avg
  apply Finset.sum_le_sum
  intro z _
  rcases (mass_good p z).eq_or_lt with hz|hz
  · rw [←hz,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (point T H U hz b S) hz.le

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Majority
