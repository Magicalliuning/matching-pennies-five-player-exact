import OrderedPatterns

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Ordered
open BinaryReduction (I)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F G : Kernel ι}
  {S : Finset ι} {i : ι}

def choose (S : Finset ι) (i : ι) (u v x : Roll ι) :=
  patch S x (if x i then u else v)

omit [Fintype ι] in
theorem choose_mono {u v : Roll ι} (h : v≤u) (S : Finset ι) (i : ι) :
    Monotone (choose S i u v) := by
  intro x y hxy j
  by_cases hj : j∈S
  · have he := hxy i
    cases hx : x i <;> cases hy : y i <;> simp [choose,patch,hj,hx,hy] at he ⊢
    · exact h j
    exact ((by decide : ¬true≤false) he).elim
  simpa only [choose,patch,if_neg hj] using hxy j

def sectionAt (p : Bias ι) (S : Finset ι) (F : Kernel ι) (y : Roll ι) :=
  avg p (fun x => F (patch S x y))

lemma section_eq (p : Bias ι) (S : Finset ι) (F : Kernel ι) :
    avg p (sectionAt p S F) = avg p F := by
  unfold sectionAt
  rw [interchange]
  exact patch_avg S p F

lemma section_mono (p : Bias ι) (S : Finset ι) (h : Monotone F) :
    Monotone (sectionAt p S F) := by
  intro x y hxy
  apply avg_mono
  intro z
  apply h
  intro j
  by_cases hj : j∈S
  · simpa only [patch,if_pos hj] using hxy j
  simp [patch,hj]

omit [Fintype ι] in
lemma ignore (hi : i∈S) (x y : Roll ι) (b : Bool) :
    patch S (Function.update x i b) y=patch S x y := by
  funext j
  by_cases h : j=i
  · simp [patch,h,hi]
  simp [patch,h]

lemma choose_eq (hi : i∈S) (u v : Roll ι) (p : Bias ι) (a : I) (F : Kernel ι) :
    avg (Function.update p i a) (F ∘ choose S i u v) =
      (a:ℝ)*sectionAt p S F u+(1-(a:ℝ))*sectionAt p S F v := by
  rw [Cell.refresh]
  simp only [Function.comp_apply,choose,Function.update_self,Bool.false_eq_true,↓reduceIte,
    ignore hi,sectionAt]

theorem block (p : Bias ι) (hi : i∈S) (F G : Kernel ι) (hf : Monotone F) :
    ∃ (u v : Roll ι) (a : I), v≤u ∧
      avg p F ≤ avg (Function.update p i a) (F ∘ choose S i u v) ∧
      avg p G ≤ avg (Function.update p i a) (G ∘ choose S i u v) := by
  obtain ⟨u,v,a,h,h1,h2⟩ := comparable p _ (sectionAt p S G) (section_mono p S hf)
  rw [section_eq] at h1 h2
  exact ⟨u,v,a,h,by rw [choose_eq hi];exact h1,by rw [choose_eq hi];exact h2⟩

def setBit (i : ι) (b : Bool) (z : Roll ι) := Function.update z i b

def equal (i j : ι) (z : Roll ι) := Function.update z j (z i)

omit [Fintype ι] in
lemma pair_forms {i j : ι} (hne : i≠j) {u v : Roll ι} (h : v≤u) :
    choose {i,j} i u v = equal i j ∨
    (∃ b, choose {i,j} i u v=setBit j b) ∨
    (∃ b, choose {i,j} i u v=fun z => Function.update (Function.update z i b) j (z i)) ∨
    ∃ b c, choose {i,j} i u v=fun z => Function.update (Function.update z i b) j c := by
  have hi : (∀ z : Roll ι,(if z i then u else v) i=z i) ∨
      ∃ b, ∀ z : Roll ι,(if z i then u else v) i=b := by
    have h0 := h i
    cases hu : u i <;> cases hv : v i <;> simp [hu,hv] at h0
    · exact .inr ⟨false,fun z => by cases z i <;> simp [hu,hv]⟩
    · exact ((by decide : ¬true≤false) h0).elim
    · exact .inl (fun z => by cases z i <;> simp [hu,hv])
    exact .inr ⟨true,fun z => by cases z i <;> simp [hu,hv]⟩
  have hj : (∀ z : Roll ι,(if z i then u else v) j=z i) ∨
      ∃ b, ∀ z : Roll ι,(if z i then u else v) j=b := by
    have h0 := h j
    cases hu : u j <;> cases hv : v j <;> simp [hu,hv] at h0
    · exact .inr ⟨false,fun z => by cases z i <;> simp [hu,hv]⟩
    · exact ((by decide : ¬true≤false) h0).elim
    · exact .inl (fun z => by cases z i <;> simp [hu,hv])
    exact .inr ⟨true,fun z => by cases z i <;> simp [hu,hv]⟩
  have base : choose {i,j} i u v=fun z => Function.update (Function.update z i
      ((if z i then u else v) i)) j ((if z i then u else v) j) := by
    funext z k
    by_cases h1 : k=j
    · simp [choose,patch,h1]
    by_cases h2 : k=i
    · simp [choose,patch,h2,hne]
    simp [choose,patch,h1,h2]
  rcases hi with hi|⟨b,hi⟩ <;> rcases hj with hj|⟨c,hj⟩
  · left; rw [base];simp only [hi,hj,Function.update_eq_self];rfl
  · right;left;exact ⟨c,by rw [base];simp only [hi,hj,Function.update_eq_self];rfl⟩
  · exact .inr (.inr (.inl ⟨b,by rw [base];simp only [hi,hj]⟩))
  exact .inr (.inr (.inr ⟨b,c,by rw [base];simp only [hi,hj]⟩))

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Ordered
