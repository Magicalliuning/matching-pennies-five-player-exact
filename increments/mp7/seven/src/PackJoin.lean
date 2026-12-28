import PackTest
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pack

def Model (w n : ℕ) (X : ℕ → ℝ) (A : Word) (a : ℝ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i < n, f i ≤ A.height) ∧ A.value = line (base w) n f ∧
    a = ∑ i ∈ Finset.range n, (f i:ℝ)*X i

noncomputable def row (k : ℕ) (x y : ℝ) := fun i : ℕ => x^(i%k)*y^(i/k)
noncomputable def join (n : ℕ) (X Y : ℕ → ℝ) := fun i : ℕ => X (i%n)*Y (i/n)
def next (w n : ℕ) := (w+1)*n-1

variable {w k n m : ℕ} {x y a b : ℝ} {A B : Word} {X Y : ℕ → ℝ}

lemma next_base (w : ℕ) (hn : 0<n) : base (next w n)=base w^n := by
  rw [base_eq,base_eq,←pow_mul,next,Nat.sub_add_cancel (by exact Nat.mul_pos (by omega) hn)]

lemma Rep.model (h : Rep w k x y A a) (hx : A.dx<k) (hy : A.dx+k*A.dy<n) :
    Model w n (row k x y) A a := by
  obtain ⟨T,t,i,j,c,hh,hc,hv,he⟩ := h
  have hn (p : T) : i p+k*j p<n := lt_of_le_of_lt
    (Nat.add_le_add (hh p).1 (Nat.mul_le_mul_left _ (hh p).2)) hy
  refine ⟨coeff i j c k,?_,hv.trans (to_line hn c),?_⟩
  · intro e _
    rw [hc]
    exact Finset.sum_le_sum (fun p _ => by split;exact le_rfl;exact Nat.zero_le _)
  · simp only [row,←mul_assoc]
    exact he.trans (split_real hn (fun p => (hh p).1.trans_lt hx) c x y)

lemma Model.add (h : Model w n X A a) (g : Model w n X B b) :
    Model w n X (A.plus B) (a+b) := by
  obtain ⟨f,hf,hA,rfl⟩ := h
  obtain ⟨u,hu,hB,rfl⟩ := g
  refine ⟨fun i => f i+u i,fun i hi => Nat.add_le_add (hf i hi) (hu i hi),?_,?_⟩
  · simp only [Word.plus,hA,hB,line,add_mul,Finset.sum_add_distrib]
  · simp only [Nat.cast_add,add_mul,Finset.sum_add_distrib]

lemma unfold_grid {R : Type} [AddCommMonoid R] (hn : 0<n) (m : ℕ) (f : ℕ → ℕ → R) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, f i j) =
      ∑ u ∈ Finset.range (n*m), f (u%n) (u/n) := by
  rw [←Finset.sum_product']
  have h1 (p : ℕ × ℕ) (hp : p ∈ Finset.range n ×ˢ Finset.range m) :
      (p.1+n*p.2)%n=p.1 ∧ (p.1+n*p.2)/n=p.2 := by
    have hx := Finset.mem_range.mp (Finset.mem_product.mp hp).1
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,Nat.add_mul_div_left _ _ hn,
      Nat.div_eq_of_lt hx,zero_add]
    exact ⟨rfl,rfl⟩
  apply Finset.sum_bij (fun p _ => p.1+n*p.2)
  · intro p hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    have h2 := Nat.mul_le_mul_left n (Nat.succ_le_of_lt (Finset.mem_range.mp hb))
    rw [Nat.mul_succ] at h2
    exact Finset.mem_range.mpr (by have h0 := Finset.mem_range.mp ha;omega)
  · intro p hp q hq he
    obtain ⟨ha,hb⟩ := h1 p hp
    rw [he,(h1 q hq).1] at ha
    rw [he,(h1 q hq).2] at hb
    exact Prod.ext ha.symm hb.symm
  · intro t ht
    refine ⟨(t%n,t/n),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt t hn),
      Finset.mem_range.mpr ?_⟩,Nat.mod_add_div _ _⟩
    rw [Nat.div_lt_iff_lt_mul hn,mul_comm]
    exact Finset.mem_range.mp ht
  · intro p hp
    rw [(h1 p hp).1,(h1 p hp).2]

lemma Model.times (hn : 0<n) (h : Model w n X A a) (g : Model (next w n) m Y B b) :
    Model w (n*m) (join n X Y) (A.times B) (a*b) := by
  obtain ⟨f,hf,hA,rfl⟩ := h
  obtain ⟨u,hu,hB,rfl⟩ := g
  refine ⟨fun i => f (i%n)*u (i/n),?_,?_,?_⟩
  · intro i hi
    exact Nat.mul_le_mul (hf _ (Nat.mod_lt _ hn))
      (hu _ ((Nat.div_lt_iff_lt_mul hn).mpr (by rwa [mul_comm])))
  · simp only [Word.times,hA,hB,next_base _ hn,line,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm,unfold_grid hn]
    apply Finset.sum_congr rfl
    intro i _
    rw [←pow_mul]
    have he : base w^i=base w^(i%n)*base w^(n*(i/n)) := by
      rw [←pow_add,Nat.mod_add_div]
    rw [he]
    ring
  · simp only [Finset.sum_mul,Finset.mul_sum,Nat.cast_mul,join]
    rw [Finset.sum_comm,unfold_grid hn]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem Model.compare (ha : Model w n X A a) (hb : Model w n X B b)
    (hx : ∀ i, 0 ≤ X i) (h1 : A.height<bit w) (h2 : B.height<bit w)
    (h3 : accepts w n A.value B.value=true) : b ≤ a := by
  obtain ⟨f,hf,hA,rfl⟩ := ha
  obtain ⟨g,hg,hB,rfl⟩ := hb
  rw [hA,hB] at h3
  apply Finset.sum_le_sum
  intro i hi
  have hh := digits (fun k h => (hf k h).trans_lt h1) (fun k h => (hg k h).trans_lt h2)
    h3 (Finset.mem_range.mp hi)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) (hx _)

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pack
