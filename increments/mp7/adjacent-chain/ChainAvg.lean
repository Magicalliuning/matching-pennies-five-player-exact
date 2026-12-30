import ChainScalar

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Chain
open BinaryReduction (I)
open Box (orient shade)
noncomputable section

structure Three (ι : Type) where
  l : ι
  m : ι
  r : ι
  lm : l ≠ m
  lr : l ≠ r
  mr : m ≠ r

variable {ι : Type} [DecidableEq ι] (s : Three ι) (b : Bool)

def put (x : Roll ι) (i j k : Bool) :=
  Function.update (Function.update (Function.update x s.r (shade b k))
    s.m (shade b j)) s.l (shade b i)

lemma put_l (x : Roll ι) (i j k : Bool) : put s b x i j k s.l=shade b i := by
  simp [put]

lemma put_m (x : Roll ι) (i j k : Bool) : put s b x i j k s.m=shade b j := by
  simp [put,s.lm.symm]

lemma put_r (x : Roll ι) (i j k : Bool) : put s b x i j k s.r=shade b k := by
  simp [put,s.lr.symm,s.mr.symm]

lemma put_else (x : Roll ι) (i j k : Bool) {e : ι}
    (hl : e≠s.l) (hm : e≠s.m) (hr : e≠s.r) : put s b x i j k e = x e := by
  simp [put,hl,hm,hr]

lemma override (x : Roll ι) (i j k a c d : Bool) :
    put s b (put s b x i j k) a c d=put s b x a c d := by
  funext e
  by_cases h1 : e=s.l
  · rw [h1,put_l,put_l]
  by_cases h2 : e=s.m
  · rw [h2,put_m,put_m]
  by_cases h3 : e=s.r
  · rw [h3,put_r,put_r]
  rw [put_else _ _ _ _ _ _ h1 h2 h3,put_else _ _ _ _ _ _ h1 h2 h3,
    put_else _ _ _ _ _ _ h1 h2 h3]

def change (p : Bias ι) (a u c : I) :=
  Box.write (Box.write (Box.write p s.r b c) s.m b u) s.l b a

def slice (F : Kernel ι) (x : Roll ι) : Triple := fun i j k => F (put s b x i j k)

def high (F : Kernel ι) : Kernel ι :=
  fun x => single (slice s b F x) (decide (x s.l=b)) (decide (x s.m=b)) false

def low (G : Kernel ι) : Kernel ι :=
  fun x => rest (slice s b G x) (decide (x s.l=b)) (decide (x s.m=b)) false

lemma shade_iff (b u : Bool) : decide (shade b u=b)=u := by cases b <;> cases u <;> rfl

lemma slice_override (F : Kernel ι) (x : Roll ι) (i j k : Bool) :
    slice s b F (put s b x i j k)=slice s b F x := by
  funext u v w
  exact congrArg F (override s b x i j k u v w)

lemma high_slice (F : Kernel ι) (x : Roll ι) :
    slice s b (high s b F) x = single (slice s b F x) := by
  funext i j k
  simp only [slice,high,put_l,put_m,shade_iff,slice_override]
  rfl

lemma low_slice (G : Kernel ι) (x : Roll ι) :
    slice s b (low s b G) x = rest (slice s b G x) := by
  funext i j k
  simp only [slice,low,put_l,put_m,shade_iff,slice_override]
  rfl

def Rule (F G : Kernel ι) :=
  (∀ x, 0<F x → x s.l=b ∧ x s.m=b ∧ x s.r=b) ∧
  (∀ y, 0<G y → y s.m=b → y s.l≠b ∧ y s.r≠b)

variable {F G : Kernel ι}
lemma rules (h : Rule s b F G) (x : Roll ι) :
    concentrated (slice s b F x) ∧ avoids (slice s b G x) := by
  constructor
  · intro i j k hf
    have hh := h.1 (put s b x i j k) hf
    rw [put_l,put_m,put_r] at hh
    exact ⟨by rw [←shade_iff b i,hh.1]; simp,by rw [←shade_iff b j,hh.2.1];simp,
      by rw [←shade_iff b k,hh.2.2];simp⟩
  intro i j k hg hj
  have ht := h.2 (put s b x i j k) hg (by rw [put_m,hj];rfl)
  rw [put_l,put_r] at ht
  exact ⟨by rw [←shade_iff b i];simp [ht.1],by rw [←shade_iff b k];simp [ht.2]⟩

lemma high_le (h : ∀ x,F x≤1) : ∀ x,high s b F x≤1 := by
  intro x
  unfold high single slice
  split
  · exact h _
  exact zero_le_one

lemma low_le (G : Kernel ι) : ∀ x,low s b G x≤1 := by
  intro x
  unfold low rest
  split <;> norm_num

variable [Fintype ι]

lemma change_avg (p : Bias ι) (a u c : I) (F : Kernel ι) :
    avg (change s b p a u c) F = avg p (fun x => cube a u c (slice s b F x)) := by
  simp only [change,Box.write_avg,cube,SharedDice.Alternating.mean,avg_law]
  rfl

lemma initial (p : Bias ι) (F : Kernel ι) :
    avg p F = avg p (fun x => cube (orient b (p s.l)) (orient b (p s.m))
      (orient b (p s.r)) (slice s b F x)) := by
  rw [←change_avg]
  simp only [change,Box.write,Box.twice,Function.update_eq_self]

def bias (p : Bias ι) :=
  let a := orient b (p s.l)
  let u := orient b (p s.m)
  let c := orient b (p s.r)
  change s b p (arm a c) (centre a u c) c

theorem gain (p : Bias ι) (h : Rule s b F G) (hg : ∀ x,G x≤1) :
    avg p F ≤ avg (bias s b p) (high s b F) ∧
    avg p G ≤ avg (bias s b p) (low s b G) := by
  constructor
  · unfold bias
    rw [initial s b p F,change_avg]
    refine avg_mono p ?_
    intro x
    rw [high_slice]
    exact front _ _ _ (rules s b h x).1
  unfold bias
  rw [initial s b p G,change_avg]
  refine avg_mono p ?_
  intro x
  rw [low_slice]
  exact back _ _ _ (rules s b h x).2 (fun _ _ _ => hg _)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Chain
