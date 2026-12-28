import PackDigits
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pack

structure Word where
  dx : ℕ
  dy : ℕ
  height : ℕ
  value : ℕ

def Word.plus (a b : Word) : Word :=
  ⟨max a.dx b.dx,max a.dy b.dy,a.height+b.height,a.value+b.value⟩
def Word.times (a b : Word) : Word :=
  ⟨a.dx+b.dx,a.dy+b.dy,a.height*b.height,a.value*b.value⟩
def Word.atom (w k i j c : ℕ) : Word :=
  ⟨i,j,c,c*bit ((w+1)*(i+k*j))⟩

def Rep (w k : ℕ) (x y : ℝ) (D : Word) (a : ℝ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (i j c : T → ℕ),
    (∀ p, i p ≤ D.dx ∧ j p ≤ D.dy) ∧
    D.height = ∑ p, c p ∧
    D.value = ∑ p, c p*base w^(i p+k*j p) ∧
    a = ∑ p, (c p:ℝ)*x^(i p)*y^(j p)

variable {w k n : ℕ} {x y a b : ℝ} {A B : Word}

lemma atom (w k i j c : ℕ) (x y : ℝ) :
    Rep w k x y (Word.atom w k i j c) (c*x^i*y^j) := by
  refine ⟨Unit,inferInstance,fun _ => i,fun _ => j,fun _ => c,?_⟩
  simp [Word.atom,bit_eq,base_eq,pow_mul]

lemma Rep.add (ha : Rep w k x y A a) (hb : Rep w k x y B b) :
    Rep w k x y (A.plus B) (a+b) := by
  obtain ⟨T,t,i,j,c,ht,hc,hv,he⟩ := ha
  obtain ⟨U,u,r,s,d,hu,hd,hw,hf⟩ := hb
  refine ⟨T ⊕ U,inferInstance,Sum.elim i r,Sum.elim j s,Sum.elim c d,?_,?_,?_,?_⟩
  · rintro (v|v)
    · exact ⟨(ht v).1.trans (le_max_left _ _),(ht v).2.trans (le_max_left _ _)⟩
    · exact ⟨(hu v).1.trans (le_max_right _ _),(hu v).2.trans (le_max_right _ _)⟩
  · simp [Fintype.sum_sum_type,Word.plus,hc,hd]
  · simp [Fintype.sum_sum_type,Word.plus,hv,hw]
  · simp [Fintype.sum_sum_type,he,hf]

lemma Rep.mul (ha : Rep w k x y A a) (hb : Rep w k x y B b) :
    Rep w k x y (A.times B) (a*b) := by
  obtain ⟨T,t,i,j,c,ht,hc,hv,he⟩ := ha
  obtain ⟨U,u,r,s,d,hu,hd,hw,hf⟩ := hb
  refine ⟨T × U,inferInstance,fun p => i p.1+r p.2,fun p => j p.1+s p.2,
    fun p => c p.1*d p.2,?_,?_,?_,?_⟩
  · exact fun p => ⟨Nat.add_le_add (ht p.1).1 (hu p.2).1,Nat.add_le_add (ht p.1).2 (hu p.2).2⟩
  · simp only [Word.times,hc,hd,Finset.sum_mul,Finset.mul_sum,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  · simp only [Word.times,hv,hw,Finset.sum_mul,Finset.mul_sum,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    rw [show i p+r q+k*(j p+s q)=(i p+k*j p)+(r q+k*s q) by ring,pow_add]
    ring
  · simp only [he,hf,Finset.sum_mul,Finset.mul_sum,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    rw [pow_add,pow_add,Nat.cast_mul]
    ring

def coeff {T : Type} [Fintype T] (i j c : T → ℕ) (k h : ℕ) :=
  ∑ p, if i p+k*j p=h then c p else 0

lemma to_line {T : Type} [Fintype T] {i j : T → ℕ}
    (h : ∀ p, i p+k*j p<n) (c : T → ℕ) :
    (∑ p, c p*base w^(i p+k*j p))=line (base w) n (coeff i j c k) := by
  unfold line coeff
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm (s:=Finset.range n)]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_ite_eq,if_pos (Finset.mem_range.mpr (h p))]

lemma split_real {T : Type} [Fintype T] {i j : T → ℕ}
    (h : ∀ p, i p+k*j p<n) (hk : ∀ p, i p<k) (c : T → ℕ) (x y : ℝ) :
    (∑ p, (c p:ℝ)*x^(i p)*y^(j p)) =
      ∑ e ∈ Finset.range n, (coeff i j c k e:ℝ)*x^(e%k)*y^(e/k) := by
  unfold coeff
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm (s:=Finset.range n)]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_ite_eq,if_pos (Finset.mem_range.mpr (h p)),Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (hk p),Nat.add_mul_div_left _ _ (Nat.zero_le _ |>.trans_lt (hk p)),
    Nat.div_eq_of_lt (hk p),zero_add]

theorem Rep.unroll (ha : Rep w k x y A a) (hx : A.dx<k) (hy : A.dx+k*A.dy<n)
    (h : A.height<bit w) :
    ∃ f : ℕ → ℕ, (∀ e < n, f e < bit w) ∧ A.value=line (base w) n f ∧
      a = ∑ e ∈ Finset.range n, (f e:ℝ)*x^(e%k)*y^(e/k) := by
  obtain ⟨T,t,i,j,c,hh,hc,hv,he⟩ := ha
  have hn (p : T) : i p+k*j p<n := lt_of_le_of_lt
    (Nat.add_le_add (hh p).1 (Nat.mul_le_mul_left _ (hh p).2)) hy
  refine ⟨coeff i j c k,?_,hv.trans (to_line hn c),
    he.trans (split_real hn (fun p => (hh p).1.trans_lt hx) c x y)⟩
  intro e _
  rw [hc] at h
  exact lt_of_le_of_lt (Finset.sum_le_sum (fun p _ => by
    split
    · exact le_rfl
    · exact Nat.zero_le _)) h

def bounded (w k n : ℕ) (A : Word) : Bool :=
  decide (A.dx<k) && decide (A.dx+k*A.dy<n) && decide (A.height<bit w)

def covers (w k n : ℕ) (A B : Word) : Bool :=
  bounded w k n A && bounded w k n B && accepts w n A.value B.value

theorem Rep.compare (ha : Rep w k x y A a) (hb : Rep w k x y B b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : covers w k n A B=true) : b ≤ a := by
  simp only [covers,bounded,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,⟨⟨h4,h5⟩,h6⟩⟩,h7⟩ := h
  obtain ⟨f,hf,hA,hA'⟩ := ha.unroll h1 h2 h3
  obtain ⟨g,hg,hB,hB'⟩ := hb.unroll h4 h5 h6
  rw [hA,hB] at h7
  rw [hA',hB']
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (digits hf hg h7 (Finset.mem_range.mp hi))) (pow_nonneg hx _)) (pow_nonneg hy _)

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pack
