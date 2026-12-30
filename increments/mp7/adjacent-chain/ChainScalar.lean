import BoxMove

/-! Compress two consecutive AND gates. Both possible orders of the arm
biases are included. Inputs on the other arms may be read by different
players. No product or independence condition on their response tables
is needed beyond independence of the dice. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Chain
open BinaryReduction (I)
open SharedDice.Alternating (mean)
noncomputable section

abbrev Triple := Bool → Bool → Bool → ℝ

def cube (a b c : ℝ) (F : Triple) :=
  mean a fun i => mean b fun j => mean c fun k => F i j k

lemma mean_mono {x : ℝ} (hx : x∈Set.Icc (0:ℝ) 1) {f g : Bool → ℝ}
    (h : ∀ i,f i≤g i) : mean x f≤mean x g :=
  add_le_add (mul_le_mul_of_nonneg_left (h true) hx.1)
    (mul_le_mul_of_nonneg_left (h false) (sub_nonneg.mpr hx.2))

lemma cube_mono (a b c : I) {F G : Triple} (h : ∀ i j k,F i j k≤G i j k) :
    cube a b c F≤cube a b c G :=
  mean_mono a.property fun i => mean_mono b.property fun j => mean_mono c.property (h i j)

def arm (a c : I) : I := min a c

def centre (a b c : I) : I :=
  ⟨(b:ℝ)*max (a:ℝ) (c:ℝ),mul_nonneg b.property.1 (a.property.1.trans (le_max_left _ _)),
    mul_le_one₀ b.property.2 (a.property.1.trans (le_max_left _ _))
      (max_le a.property.2 c.property.2)⟩

def concentrated (F : Triple) := ∀ i j k, 0<F i j k → i=true ∧ j=true ∧ k=true
def avoids (G : Triple) := ∀ i j k, 0<G i j k → j=true → i=false ∧ k=false

def any (G : Triple) := ∃ i j k, 0<G i j k
def both (G : Triple) := (∃ j k, 0<G true j k) ∧ (∃ i j, 0<G i j true)

def single (F : Triple) : Triple := fun i j _ => if i && j then F true true true else 0
open Classical in
def rest (G : Triple) : Triple := fun i j _ =>
  if j=false ∧ any G ∧ (i=true → both G) then 1 else 0

lemma product (a b c : I) :
    (arm a c:ℝ)*(centre a b c:ℝ)=(a:ℝ)*b*c := by
  rcases le_total a c with h|h
  · simp only [arm,centre,min_eq_left h,max_eq_right (show (a:ℝ)≤c from h)]
    ring
  simp only [arm,centre,min_eq_right h,max_eq_left (show (c:ℝ)≤a from h)]
  ring

theorem front (a b c : I) {F : Triple} (h : concentrated F) :
    cube a b c F ≤ cube (arm a c) (centre a b c) c (single F) := by
  let V : Triple := fun i j k => if i && j && k then F true true true else 0
  have hv : ∀ i j k,F i j k≤V i j k := by
    intro i j k
    by_cases hu : i=true ∧ j=true ∧ k=true
    · simp [V,hu.1,hu.2.1,hu.2.2]
    have hf : ¬(i && j && k)=true := by simp [and_assoc,hu]
    exact (le_of_not_gt (mt (h i j k) hu)).trans_eq (if_neg hf).symm
  refine (cube_mono a b c hv).trans_eq ?_
  have hh := product a b c
  simp [cube,mean,single,V]
  linear_combination -(F true true true)*hh

lemma simple_high (a b c : I) {G : Triple} (h : avoids G) (hg : ∀ i j k,G i j k≤1) :
    cube a b c G ≤ 1-(centre a b c:ℝ) := by
  let V : Triple := fun i j k => if j && (i || k) then 0 else 1
  have hm : cube a b c G≤cube a b c V := by
    apply cube_mono
    intro i j k
    unfold V
    split
    · next h1 =>
      apply le_of_not_gt
      intro hp
      simp only [Bool.and_eq_true] at h1
      obtain ⟨h2,h3⟩ := h i j k hp h1.1
      simp [h2,h3] at h1
    exact hg i j k
  have he : cube a b c V = 1-(b:ℝ)*((a:ℝ)+c-a*c) := by
    simp [cube,mean,V]
    ring
  rw [he] at hm
  refine hm.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ b.property.1) 1)
  apply max_le
  · linarith only [mul_nonneg c.property.1 (sub_nonneg.mpr a.property.2)]
  linarith only [mul_nonneg a.property.1 (sub_nonneg.mpr c.property.2)]

lemma simple_low (a b c : I) {G : Triple} (h : avoids G) (hg : ∀ i j k,G i j k≤1)
    (hn : ¬both G) :
    cube a b c G ≤ (1-(arm a c:ℝ))*(1-(centre a b c:ℝ)) := by
  have bound_left : (1-(a:ℝ))*(1-(b:ℝ)*c)≤(1-(arm a c:ℝ))*(1-(centre a b c:ℝ)) := by
    rcases le_total a c with hu|hu
    · simp [arm,centre,min_eq_left hu,max_eq_right (show (a:ℝ)≤c from hu)]
    simp only [arm,centre,min_eq_right hu,max_eq_left (show (c:ℝ)≤a from hu)]
    linarith only [mul_nonneg (sub_nonneg.mpr (show (c:ℝ)≤a from hu)) (sub_nonneg.mpr b.property.2)]
  have bound_right : (1-(c:ℝ))*(1-(b:ℝ)*a)≤(1-(arm a c:ℝ))*(1-(centre a b c:ℝ)) := by
    rcases le_total a c with hu|hu
    · simp only [arm,centre,min_eq_left hu,max_eq_right (show (a:ℝ)≤c from hu)]
      linarith only [mul_nonneg (sub_nonneg.mpr (show (a:ℝ)≤c from hu)) (sub_nonneg.mpr b.property.2)]
    simp [arm,centre,min_eq_right hu,max_eq_left (show (c:ℝ)≤a from hu)]
  rcases not_and_or.mp hn with hx|hx
  · let V : Triple := fun i j k => if i || (j && k) then 0 else 1
    have hm : cube a b c G≤cube a b c V := by
      apply cube_mono
      intro i j k
      unfold V
      split
      · next he =>
        apply le_of_not_gt
        intro hp
        simp only [Bool.or_eq_true,Bool.and_eq_true] at he
        rcases he with rfl|⟨hj,hk⟩
        · exact hx ⟨j,k,hp⟩
        exact Bool.false_ne_true ((h i j k hp hj).2.symm.trans hk)
      exact hg i j k
    have he : cube a b c V=(1-(a:ℝ))*(1-(b:ℝ)*c) := by simp [cube,mean,V]; ring_nf; simp
    exact hm.trans (he.le.trans bound_left)
  let V : Triple := fun i j k => if k || (j && i) then 0 else 1
  have hm : cube a b c G≤cube a b c V := by
    apply cube_mono
    intro i j k
    unfold V
    split
    · next he =>
      apply le_of_not_gt
      intro hp
      simp only [Bool.or_eq_true,Bool.and_eq_true] at he
      rcases he with rfl|⟨hj,hi⟩
      · exact hx ⟨i,j,hp⟩
      exact Bool.false_ne_true ((h i j k hp hj).1.symm.trans hi)
    exact hg i j k
  have he : cube a b c V=(1-(c:ℝ))*(1-(b:ℝ)*a) := by simp [cube,mean,V]; ring
  exact hm.trans (he.le.trans bound_right)

theorem back (a b c : I) {G : Triple} (h : avoids G) (hg : ∀ i j k,G i j k≤1) :
    cube a b c G ≤ cube (arm a c) (centre a b c) c (rest G) := by
  by_cases he : any G
  · by_cases hh : both G
    · apply (simple_high a b c h hg).trans_eq
      simp [cube,mean,rest,he,hh]
      ring
    apply (simple_low a b c h hg hh).trans_eq
    simp [cube,mean,rest,he,hh]
  have hm : cube a b c G ≤ cube a b c (fun _ _ _ => 0) :=
    cube_mono a b c (fun i j k => le_of_not_gt fun h0 => he ⟨i,j,k,h0⟩)
  exact hm.trans_eq (by simp [cube,mean,rest,he])

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Chain
