import CellAverage
import Alternating

/-! Remove one of four inputs without assuming that the original biases are
optimal. Only two local conditions on the sections of the two scores are used. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Box
open BinaryReduction (I)
open SharedDice.Alternating
noncomputable section

def shade (b s : Bool) := if s then b else !b

def orient (b : Bool) (x : I) : I :=
  if b then x else ⟨1-(x:ℝ),sub_nonneg.mpr x.property.2,sub_le_self _ x.property.1⟩

lemma twice (b : Bool) (x : I) : orient b (orient b x) = x := by
  cases b <;> ext <;> simp [orient]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Axes (ι : Type) where
  i : ι
  j : ι
  k : ι
  l : ι
  ij : i ≠ j
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l

def write (p : Bias ι) (d : ι) (b : Bool) (x : I) := Function.update p d (orient b x)

lemma write_avg (p : Bias ι) (d : ι) (b : Bool) (x : I) (F : Kernel ι) :
    avg (write p d b x) F =
      mean x fun r => avg p (fun z => F (Function.update z d (shade b r))) := by
  rw [write, Cell.refresh]
  cases b <;> simp [mean,orient,shade,add_comm]

variable (s : Axes ι) (b : Bool)
def set (z : Roll ι) (i j k l : Bool) : Roll ι :=
  Function.update (Function.update (Function.update (Function.update z
    s.l (shade b l)) s.k (shade b k)) s.j (shade b j)) s.i (shade b i)

def rescale (p : Bias ι) (x y u v : I) :=
  write (write (write (write p s.l b v) s.k b u) s.j b y) s.i b x

def sectionAvg (p : Bias ι) (F : Kernel ι) : Four :=
  fun i j k l => avg p (fun z => F (set s b z i j k l))

lemma rescale_avg (p : Bias ι) (x y u v : I) (F : Kernel ι) :
    avg (rescale s b p x y u v) F = quad x y u v (sectionAvg s b p F) := by
  simp only [rescale,write_avg]
  rfl

lemma original (p : Bias ι) (F : Kernel ι) :
    avg p F = quad (orient b (p s.i)) (orient b (p s.j))
      (orient b (p s.k)) (orient b (p s.l)) (sectionAvg s b p F) := by
  rw [←rescale_avg]
  simp only [rescale,write,twice,Function.update_eq_self]

def Force (F : Four) :=
  ∀ i j k l, (i=false ∨ j=false ∨ k=false ∨ l=false) → F i j k l=0

lemma force_avg (p : Bias ι) {F : Kernel ι}
    (hf : ∀ z, Force (fun i j k l => F (set s b z i j k l))) :
    Force (sectionAvg s b p F) := by
  intro i j k l h
  calc
    _ = avg p (fun _ => 0) := congrArg (avg p) (funext fun z => hf z i j k l h)
    _ = 0 := avg_const p 0

lemma good_avg (p : Bias ι) {G : Kernel ι}
    (hg : ∀ z, Good (fun i j k l => G (set s b z i j k l))) :
    Good (sectionAvg s b p G) := by
  refine ⟨fun i j => congrArg (avg p) (funext fun z => (hg z).left i j),
    fun k l => congrArg (avg p) (funext fun z => (hg z).right k l),?_,?_⟩
  · have h := avg_nonneg (fun z => (hg z).side₁) p
    unfold corner at h
    rw [avg_add,avg_sub,avg_sub] at h
    exact h
  have h := avg_nonneg (fun z => (hg z).side₂) p
  unfold corner at h
  rw [avg_add,avg_sub,avg_sub] at h
  exact h

def Fixed (p : Bias ι) := ∃ i, p i = 0 ∨ p i = 1

omit [Fintype ι] [DecidableEq ι] in
lemma interior {p : Bias ι} (h : ¬Fixed p) (i : ι) :
    (orient b (p i) : ℝ) ∈ Set.Ioo (0:ℝ) 1 := by
  have h0 : 0 < (p i : ℝ) := (p i).property.1.lt_of_ne fun e =>
    h ⟨i,Or.inl (Subtype.ext e.symm)⟩
  have h1 : (p i : ℝ) < 1 := (p i).property.2.lt_of_ne fun e =>
    h ⟨i, Or.inr (Subtype.ext e)⟩
  cases b
  · change 0<1-(p i:ℝ) ∧ 1-(p i:ℝ)<1
    exact ⟨sub_pos.mpr h1, sub_lt_self _ h0⟩
  exact ⟨h0,h1⟩

omit [Fintype ι] in
lemma boundary (p : Bias ι) (x y u v : I) (h : Boundary x y u v) :
    Fixed (rescale s b p x y u v) := by
  have e (w : I) (hw : (w:ℝ)=1) : orient b w = 0 ∨ orient b w = 1 := by
    rcases b with _|_
    · exact Or.inl (Subtype.ext (sub_eq_zero.mpr hw.symm))
    exact Or.inr (Subtype.ext hw)
  rcases h.2.2.2.2 with hx|hy|hu|hv
  · exact ⟨s.i,by simpa only [rescale,write,Function.update_self] using e x hx⟩
  · exact ⟨s.j,by simpa only [rescale,write,Function.update_of_ne s.ij.symm,
      Function.update_self] using e y hy⟩
  · exact ⟨s.k,by simpa only [rescale,write,Function.update_of_ne s.ik.symm,
      Function.update_of_ne s.jk.symm,Function.update_self] using e u hu⟩
  exact ⟨s.l,by simpa only [rescale,write,Function.update_of_ne s.il.symm,
    Function.update_of_ne s.jl.symm,Function.update_of_ne s.kl.symm,Function.update_self] using e v hv⟩

theorem eliminate (p : Bias ι) {F G : Kernel ι}
    (hf : ∀ z, Force (fun i j k l => F (set s b z i j k l)))
    (hg : ∀ z, Good (fun i j k l => G (set s b z i j k l))) :
    ∃ q : Bias ι, Fixed q ∧ avg q F = avg p F ∧ avg p G ≤ avg q G := by
  by_cases h : Fixed p
  · exact ⟨p,h,rfl,le_rfl⟩
  obtain ⟨x,y,u,v,hh,he,hm⟩ := SharedDice.Alternating.remove (good_avg s b p hg)
    (interior b h s.i) (interior b h s.j) (interior b h s.k) (interior b h s.l)
  let X : I := ⟨x,hh.1.1.le,hh.1.2⟩
  let Y : I := ⟨y,hh.2.1.1.le,hh.2.1.2⟩
  let U : I := ⟨u,hh.2.2.1.1.le,hh.2.2.1.2⟩
  let V : I := ⟨v,hh.2.2.2.1.1.le,hh.2.2.2.1.2⟩
  refine ⟨_,boundary s b p X Y U V hh,?_,?_⟩
  · rw [rescale_avg,original s b p F,all_four _ (force_avg s b p hf),
      all_four _ (force_avg s b p hf)]
    exact congrArg (fun r => r * sectionAvg s b p F true true true true) he
  rw [rescale_avg,original s b p G]
  exact hm

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Box
