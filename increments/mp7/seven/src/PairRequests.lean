import PairSide
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

lemma retain_support {p : Bias} {x y : Roll} (S : Batch) (hx : 0<mass p x)
    (hy : 0<mass p y) : 0<mass p (patch S y x) := by
  apply support.mpr
  intro d
  by_cases hd : d∈S
  · simpa only [patch,if_pos hd] using support.mp hx d
  · simpa only [patch,if_neg hd] using support.mp hy d

lemma patch_mean_external (S : Batch) (p q : Bias) (f : Kernel)
    (h : ∀ d ∈ S, q d=p d) :
    avg p (fun x => avg q (fun y => f (patch S y x))) = avg q f := by
  let g (a : Roll × Roll) := mass p a.1 * mass q a.2 * f a.2
  have he (x y : Roll) :
      mass p (patch S x y) * mass q (patch S y x) = mass p x * mass q y := by
    simp only [mass_at,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro d _
    by_cases hd : d∈S
    · simp only [patch,if_pos hd,h d hd,mul_comm]
    · simp only [patch,if_neg hd]
  calc
    _ = ∑ a, g ((patchPerm S) a) := by
      rw [Fintype.sum_prod_type]
      unfold avg
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      change mass p x*(mass q y*f (patch S y x)) =
        mass p (patch S x y)*mass q (patch S y x)*f (patch S y x)
      rw [he,mul_assoc]
    _ = ∑ a, g a := Equiv.sum_comp (patchPerm S) g
    _ = avg q f := by
      rw [Fintype.sum_prod_type]
      unfold g
      simp only [mul_assoc,← Finset.mul_sum]
      exact avg_const p (avg q f)

variable {p : Bias} {t : Tab} {w : ℝ} {x y : Roll}
namespace Layout
variable (s : Layout p t)
def Needed (x : Roll) (i : Player) := ∀ a ∈ s.A, i ∈ a.val → x a≠(!s.b)
open Classical in
def request (x : Roll) : Batch :=
  (freeSet p t).filter fun d => ∃ i ∈ d.val, s.Needed x i

lemma mem_request {d : Axis} :
    d ∈ s.request x ↔ d ∈ freeSet p t ∧ ∃ i ∈ d.val, s.Needed x i := by
  classical
  rw [request,Finset.mem_filter]

lemma req_sub (x : Roll) : s.request x ⊆ freeSet p t := fun _ h => (s.mem_request.mp h).1

lemma old_request (h : Least p t (value 7) w) (hx : Wins t p (!s.b) (patch s.A y x)) :
    Meets (!s.b) s.A s.X x ∧ Idents (!s.b) (s.B ∪ s.request x) y := by
  obtain ⟨hu,hv⟩ := s.second_trigger h hx
  constructor
  · intro i hi
    obtain ⟨a,ha,h1,h2⟩ := hv i (Finset.mem_union_left _ hi)
    have he : a ∈ s.A := (Finset.mem_union.mp ha).resolve_right
      (fun he => Finset.disjoint_left.mp (fringe_no_free p t s.b) hi (vertex_set he h1))
    exact ⟨a,he,h1,by simpa only [patch,if_pos he] using h2⟩
  intro a ha
  rcases Finset.mem_union.mp ha with hb|hj
  · have hn := Finset.disjoint_right.mp s.old_disjoint (Finset.mem_union_left _ hb)
    simpa only [patch,if_neg hn] using hu a hb
  · obtain ⟨hf,i,hi,hn⟩ := s.mem_request.mp hj
    obtain ⟨d,hd,he,hh⟩ := hv i (Finset.mem_union_right _ (vertex_set hf hi))
    have hd' : d ∈ freeSet p t := (Finset.mem_union.mp hd).resolve_left fun ha =>
      hn d ha he (by simpa only [patch,if_pos ha] using hh)
    have hu' := s.matchF.inter hd' hf he hi
    have hx' := Finset.disjoint_right.mp s.old_disjoint (Finset.mem_union_right _ hd')
    rw [←hu']
    simpa only [patch,if_neg hx'] using hh

lemma given_request (h : Least p t (value 7) w) (hx : Meets (!s.b) s.A s.X x)
    (hy : Idents (!s.b) (s.P ∪ s.request x) y) :
    win s.finalTable (!s.b) (patch s.A y x)=1 := by
  apply off_all
  intro i hi
  have viaA (hh : ∃ d ∈ s.A, i ∈ d.val ∧ x d=(!s.b)) :
      ∃ a ∈ s.newGraph, i ∈ a.val ∧ patch s.A y x a=(!s.b) := by
    obtain ⟨a,ha,h1,h2⟩ := hh
    exact ⟨a,Finset.mem_union_left _ ha,h1,by simp [patch,ha,h2]⟩
  have viaP (a) (ha : a ∈ s.P ∪ s.request x) (h1 : i ∈ a.val) :
      ∃ d ∈ s.newGraph, i ∈ d.val ∧ patch s.A y x d=(!s.b) := by
    have h2 : a ∈ s.pairsAll :=
      Finset.union_subset_union (Finset.Subset.refl s.P) (s.req_sub _) ha
    have hn := Finset.disjoint_right.mp (s.new_disjoint h) h2
    exact ⟨a,Finset.mem_union_right _ h2,h1,by simp [patch,hn,hy a ha]⟩
  rw [←s.people h] at hi
  rcases Finset.mem_union.mp hi with hxy|hm
  · rcases Finset.mem_union.mp hxy with hX|hY
    · exact viaA (hx i hX)
    · change i ∈ fringeSet p t (!s.b) at hY
      rw [←s.pared] at hY
      obtain ⟨a,ha,h1⟩ := in_vertices.mp hY
      exact viaP a (Finset.mem_union_left _ ha) h1
  · by_cases hn : s.Needed x i
    · obtain ⟨a,ha,h1⟩ := in_vertices.mp hm
      exact viaP a (Finset.mem_union_right _ (s.mem_request.mpr ⟨ha,i,h1,hn⟩)) h1
    · unfold Needed at hn
      push Not at hn
      obtain ⟨a,ha,h1,h2⟩ := hn
      exact viaA ⟨a,ha,h1,h2⟩

end Layout
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
