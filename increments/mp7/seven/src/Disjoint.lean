import MomentBound

/-! Incident signals outside a fixed group are disjoint across its players.
The averaging identities apply to real-valued response statistics. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {i j k : Player} {S T : Finset Axis} {G : Team}
variable {f g h : Kernel} {p : Bias}

def Uses (S : Finset Axis) (f : Kernel) : Prop :=
  ∀ x y : Roll, (∀ d ∈ S, x d = y d) → f x = f y

lemma avg_mono (p : Bias) (h : ∀ z, f z ≤ g z) : avg p f ≤ avg p g :=
  Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (mass_good p z)

lemma avg_const (p : Bias) (c : ℝ) : avg p (fun _ => c) = c := by
  have he : ∑ z, mass p z = 1 := by simpa [avg] using avg_one p
  unfold avg
  rw [← Finset.sum_mul,he,one_mul]

lemma avg_law (p : Bias) (a b : ℝ) (f g : Kernel) :
    avg p (fun z => a * f z + b * g z) = a*avg p f+b*avg p g := by
  unfold avg
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => by dsimp only;ring

lemma avg_add (p : Bias) (f g : Kernel) :
    avg p (fun z => f z + g z) = avg p f+avg p g := by
  simpa only [one_mul] using avg_law p 1 1 f g

lemma avg_sub (p : Bias) (f g : Kernel) :
    avg p (fun z => f z - g z) = avg p f-avg p g := by
  simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using avg_law p 1 (-1) f g

lemma avg_left (p : Bias) (a : ℝ) (f : Kernel) :
    avg p (fun z => a * f z) = a*avg p f := by
  simpa only [zero_mul,add_zero] using avg_law p a 0 f f

lemma avg_right (p : Bias) (a : ℝ) (f : Kernel) :
    avg p (fun z => f z * a) = avg p f*a := by
  simpa only [mul_comm a] using avg_left p a f

lemma avg_compl (p : Bias) (f : Kernel) :
    avg p (fun z => 1 - f z) = 1 - avg p f := by
  rw [avg_sub,avg_one]

lemma Uses.union (hf : Uses S f) (hg : Uses T g) : Uses (S ∪ T) (fun z => f z*g z) := by
  intro x y he
  dsimp only
  rw [hf x y (fun d hd => he d (Finset.mem_union.mpr (.inl hd))),
    hg x y (fun d hd => he d (Finset.mem_union.mpr (.inr hd)))]

lemma Uses.weaken (hf : Uses S f) (hs : S ⊆ T) : Uses T f :=
  fun x y he => hf x y (fun d hd => he d (hs hd))

lemma Uses.indep (hf : Uses S f) (hg : Uses T g) (hd : Disjoint S T) (p : Bias) :
    avg p (fun z => f z*g z) = avg p f * avg p g := by
  rw [← patch_avg S p (fun z => f z * g z)]
  have hf' (x y : Roll) : f (patch S x y) = f y := by
    apply hf
    intro d he
    simp [patch,he]
  have hg' (x y : Roll) : g (patch S x y) = g x := by
    apply hg
    intro d he
    have hn := Finset.disjoint_right.mp hd he
    simp [patch,hn]
  simp only [hf',hg',avg_right,avg_left]

def extAt (G : Team) (i : Player) : Finset Axis :=
  Finset.univ.filter fun d => i ∈ d.val ∧ d ∉ internal G

lemma ext_disjoint (hi : i ∈ G) (hj : j ∈ G) (hne : i ≠ j) :
    Disjoint (extAt G i) (extAt G j) := by
  apply Finset.disjoint_left.mpr
  intro d h1 h2
  have hx := (Finset.mem_filter.mp h1).2
  have hy := (Finset.mem_filter.mp h2).2
  apply hx.2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rw [spoke_only hne hx.1 hy.1]
  intro k hk
  simp [spoke,hne] at hk
  rcases hk with rfl|rfl <;> assumption

lemma output_ext {t : Tab} {z u : Roll}
    (he : ∀ d ∈ extAt G i, z d = u d) (y : Roll) :
    output t i (patch (internal G) z y) = output t i (patch (internal G) u y) := by
  unfold output
  congr 1
  funext d
  by_cases hd : d.val ∈ internal G
  · simp [patch,hd]
  · simp [patch,hd,he _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.property,hd⟩)]

lemma lamp_uses (d : Axis) (b : Bool) : Uses {d} (lamp d b) := by
  intro z y h
  unfold lamp
  rw [h d (Finset.mem_singleton_self _)]

lemma pair_internal (h : i ≠ j) : internal {i,j} = {spoke i j} := by
  ext d
  rw [Finset.mem_singleton,internal,Finset.mem_filter]
  constructor
  · rintro ⟨_,hd⟩
    apply Subtype.ext
    simp only [spoke,dif_pos h]
    exact Finset.eq_of_subset_of_card_le hd (by rw [d.property];simp [h])
  · rintro rfl
    simp [spoke,h]

lemma patch_pair (h : i ≠ j) (x y : Roll) :
    patch (internal {i,j}) x y = Function.update x (spoke i j) (y (spoke i j)) := by
  rw [pair_internal h]
  funext d
  by_cases he : d = spoke i j
  · subst d; simp [patch]
  · simp [patch,he]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
