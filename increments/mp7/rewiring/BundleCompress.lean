import BundleMerge

/-! Several independent bits assigned to one die can be compressed
to one binary input without loss in either of two expected scores. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles
open BinaryReduction (I)
open BinaryReduction.Rigidity (live mem_live)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

abbrev Decoder (ι : Type) (n : ℕ) := Die n → Bool → Roll ι

def merged (e : ι → Die n) (A : Finset (Die n)) (g : Decoder ι n)
    (x : Roll (Die n)) (z : Roll ι) : Roll ι :=
  fun i => if e i∈A then g (e i) (x (e i)) i else z i

def score (e : ι → Die n) (A : Finset (Die n)) (p : Bias ι)
    (q : Bias (Die n)) (g : Decoder ι n) (F : Kernel ι) :=
  avg q (fun x => avg p (fun z => F (merged e A g x z)))

def block (e : ι → Die n) (d : Die n) := Finset.univ.filter (fun i => e i=d)

def sectionAt (e : ι → Die n) (A : Finset (Die n)) (p : Bias ι)
    (q : Bias (Die n)) (g : Decoder ι n) (d : Die n) (F : Kernel ι) (y : Roll ι) :=
  avg q (fun x => avg p (fun z => F (merged e A g x (patch (block e d) z y))))

lemma section_mean (e : ι → Die n) (A : Finset (Die n)) (p : Bias ι)
    (q : Bias (Die n)) (g : Decoder ι n) (d : Die n) (F : Kernel ι) :
    avg p (sectionAt e A p q g d F)=score e A p q g F := by
  unfold sectionAt score
  rw [interchange p q]
  apply congrArg (avg q)
  funext x
  rw [interchange p p]
  exact patch_avg (block e d) p (fun z => F (merged e A g x z))

omit [Fintype ι] [DecidableEq ι] in
lemma merged_at (e : ι → Die n) (A : Finset (Die n)) (g : Decoder ι n)
    (d : Die n) (_hd : d∉A) (v : Bool → Roll ι) (x : Roll (Die n)) (b : Bool) (z : Roll ι) :
    ∀ i, merged e (insert d A) (Function.update g d v) (Function.update x d b) z i =
      if e i=d then v b i else merged e A g x z i := by
  intro i
  by_cases he : e i=d
  · simp [merged,he]
  simp [merged,he]

lemma step (e : ι → Die n) (A : Finset (Die n)) (p : Bias ι)
    (q : Bias (Die n)) (g : Decoder ι n) (d : Die n) (hd : d∉A) (F : Kernel ι)
    (v : Bool → Roll ι) (a : I) :
    score e (insert d A) p (Function.update q d a) (Function.update g d v) F =
      (a:ℝ)*sectionAt e A p q g d F (v true) +
      (1-(a:ℝ))*sectionAt e A p q g d F (v false) := by
  have he (x : Roll (Die n)) (b : Bool) (z : Roll ι) :
      merged e (insert d A) (Function.update g d v) (Function.update x d b) z =
        merged e A g x (patch (block e d) z (v b)) := by
    funext i
    rw [merged_at e A g d hd v x b z]
    by_cases h : e i=d
    · simp [merged,patch,block,h,hd]
    simp [merged,patch,block,h]
  unfold score sectionAt
  rw [refresh]
  simp only [he]

theorem compress (e : ι → Die n) (A : Finset (Die n)) (p : Bias ι) (F G : Kernel ι) :
    ∃ (q : Bias (Die n)) (g : Decoder ι n), live q⊆A ∧
      avg p F≤score e A p q g F ∧ avg p G≤score e A p q g G := by
  induction A using Finset.induction_on with
  | empty =>
    have h0 (g : Decoder ι n) (x : Roll (Die n)) (z : Roll ι) : merged e ∅ g x z = z := by
      funext i
      simp [merged]
    refine ⟨fun _ => 0,fun _ _ _ => false,?_,?_,?_⟩
    · intro d hd; simp [mem_live] at hd
    · simp [score,h0,avg_const]
    simp [score,h0,avg_const]
  | @insert d A hd ih =>
    obtain ⟨q,g,hq,hF,hG⟩ := ih
    obtain ⟨x,y,a,h1,h2⟩ :=
      two_patterns p (sectionAt e A p q g d F) (sectionAt e A p q g d G)
    rw [section_mean] at h1 h2
    let v : Bool → Roll ι := fun b => if b then x else y
    refine ⟨Function.update q d a,Function.update g d v,?_,?_,?_⟩
    · intro u hu
      by_cases hh : u=d
      · exact Finset.mem_insert.mpr (.inl hh)
      rw [mem_live,Function.update_of_ne hh] at hu
      exact Finset.mem_insert_of_mem (hq (mem_live.mpr hu))
    · rw [step e A p q g d hd]
      exact hF.trans h1
    rw [step e A p q g d hd]
    exact hG.trans h2

def read (e : ι → Die n) (g : Decoder ι n) (x : Roll (Die n)) : Roll ι :=
  fun i => g (e i) (x (e i)) i

theorem compress_all (e : ι → Die n) (p : Bias ι) (F G : Kernel ι) :
    ∃ (q : Bias (Die n)) (g : Decoder ι n), live q⊆Finset.univ.image e ∧
      avg p F≤avg q (F ∘ read e g) ∧ avg p G≤avg q (G ∘ read e g) := by
  obtain ⟨q,g,hq,hF,hG⟩ := compress e (Finset.univ.image e) p F G
  have he (x : Roll (Die n)) (z : Roll ι) :
      merged e (Finset.univ.image e) g x z=read e g x := by
    funext i
    exact if_pos (Finset.mem_image_of_mem e (Finset.mem_univ i))
  unfold score at hF hG
  simp only [he,avg_const] at hF hG
  exact ⟨q,g,hq,hF,hG⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles
