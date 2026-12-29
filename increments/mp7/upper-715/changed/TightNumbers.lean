import CoreShape

/-! Standalone arithmetic certificate, extracted from the seven-player
coefficient checks. There are no hypotheses about a game. -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pack

/-! Exact simultaneous checks of bounded natural coefficients. -/
def line (B n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ Finset.range n, f i*B^i
def bit (w : ℕ) : ℕ := 1 <<< w
def base (w : ℕ) : ℕ := bit (w+1)
def mask (w n : ℕ) := bit w * ((bit ((w+1)*n)-1)/(base w-1))

lemma bit_eq (w : ℕ) : bit w=2^w := by rw [bit,Nat.shiftLeft_eq,one_mul]
lemma bit_pos (w : ℕ) : 0 < bit w := by rw [bit_eq];positivity
lemma base_eq (w : ℕ) : base w=2^(w+1) := bit_eq _
lemma base_bit (w : ℕ) : base w=bit w*2 := by rw [base_eq,bit_eq,pow_succ]
lemma base_pos (w : ℕ) : 1 < base w := by rw [base_bit];have h:=bit_pos w;omega

lemma mask_eq (w n : ℕ) : mask w n=line (base w) n (fun _ => bit w) := by
  unfold mask line
  rw [←Finset.mul_sum,bit_eq ((w+1)*n),pow_mul,←base_eq]
  have hb := base_pos w
  have he := geom_sum_mul_add (base w-1) n
  rw [Nat.sub_add_cancel hb.le] at he
  rw [←he,Nat.add_sub_cancel,Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hb)]

variable {B i n w : ℕ} {f g : ℕ → ℕ}

lemma line_succ (B n : ℕ) (f : ℕ → ℕ) :
    line B (n+1) f=f 0+B*line B n (fun j => f (j+1)) := by
  unfold line
  rw [Finset.sum_range_succ',Finset.mul_sum,pow_zero,mul_one,add_comm]
  apply congrArg (f 0 + ·)
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ];ring

lemma lookup (hb : 0 < B) (h : ∀ k < n, f k < B) (hi : i<n) :
    (line B n f/B^i)%B=f i := by
  induction i generalizing n f with
  | zero =>
    cases n with
    | zero => omega
    | succ n => rw [line_succ,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h _ hi)]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [line_succ,pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (h 0 (by omega)),zero_add]
      exact ih (f:=fun j => f (j+1)) (fun j hj => h _ (by omega)) (by omega)

lemma top_bit (h : ∀ k < n, f k < base w) (hi : i<n) :
    (line (base w) n f).testBit (w+(w+1)*i)=(f i).testBit w := by
  have hh := lookup (lt_trans Nat.zero_lt_one (base_pos w)) h hi
  rw [←hh,base_eq w,←pow_mul,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  simp

def accepts (w n left right : ℕ) : Bool :=
  let z := mask w n
  ((left+z-right) &&& z) == z

theorem digits (hf : ∀ k < n, f k < bit w) (hg : ∀ k < n, g k < bit w)
    (hc : accepts w n (line (base w) n f) (line (base w) n g)=true)
    (hi : i<n) : g i ≤ f i := by
  let t := fun k => f k+bit w-g k
  have ht (k) (hk : k<n) : t k < base w := by
    unfold t
    rw [base_bit]
    have h := hf k hk
    omega
  have he : line (base w) n f + mask w n - line (base w) n g = line (base w) n t := by
    rw [mask_eq]
    have hu : line (base w) n f + line (base w) n (fun _ => bit w) =
        line (base w) n t + line (base w) n g := by
      unfold line
      rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have h := hg k (Finset.mem_range.mp hk)
      rw [←add_mul,←add_mul,Nat.sub_add_cancel (h.le.trans (Nat.le_add_left _ _))]
    rw [hu,Nat.add_sub_cancel]
  have hd : ∀ _k < n, bit w < base w := by
    intro _ _
    rw [base_bit]
    have h := bit_pos w
    omega
  have hm : (mask w n).testBit (w+(w+1)*i)=true := by
    rw [mask_eq,top_bit (f:=fun _ => bit w) hd hi,bit_eq,Nat.testBit_two_pow]
    simp
  have hw : ((line (base w) n f + mask w n - line (base w) n g) &&& mask w n)=mask w n :=
    eq_of_beq hc
  have heq := congrArg (fun z : ℕ => z.testBit (w+(w+1)*i)) hw
  change Nat.testBit _ _ = Nat.testBit _ _ at heq
  rw [he,Nat.testBit_and,hm,top_bit ht hi] at heq
  by_contra! hn
  have hh : t i < 2^w := by rw [←bit_eq];unfold t;have h := bit_pos w;omega
  rw [Nat.testBit_lt_two_pow hh] at heq
  contradiction

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pack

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

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pack

structure Ink where
  hi : Word
  lo : Word

def Ink.atom (w k i j c : ℕ) : Ink := ⟨Word.atom w k i j c,Word.atom w k 0 0 0⟩

def Ink.add (P Q : Ink) : Ink := ⟨P.hi.plus Q.hi, P.lo.plus Q.lo⟩
def Ink.sub (P Q : Ink) : Ink := ⟨P.hi.plus Q.lo, P.lo.plus Q.hi⟩
def Ink.mul (P Q : Ink) : Ink :=
  ⟨(P.hi.times Q.hi).plus (P.lo.times Q.lo), (P.hi.times Q.lo).plus (P.lo.times Q.hi)⟩

def Carries (w k : ℕ) (x y : ℝ) (P : Ink) (a : ℝ) :=
  ∃ u v, Rep w k x y P.hi u ∧ Rep w k x y P.lo v ∧ a=u-v

variable {w k n : ℕ} {x y a b : ℝ} {P Q : Ink}

lemma carries_atom (w k i j c : ℕ) (x y : ℝ) :
    Carries w k x y (Ink.atom w k i j c) (c*x^i*y^j) :=
  ⟨_,_,atom w k i j c x y,atom w k 0 0 0 x y,by simp⟩

lemma Carries.add (h : Carries w k x y P a) (g : Carries w k x y Q b) :
    Carries w k x y (P.add Q) (a+b) := by
  obtain ⟨u,v,f,l,rfl⟩ := h
  obtain ⟨z,r,p,q,rfl⟩ := g
  exact ⟨_,_,f.add p,l.add q,by ring⟩

lemma Carries.sub (h : Carries w k x y P a) (g : Carries w k x y Q b) :
    Carries w k x y (P.sub Q) (a-b) := by
  obtain ⟨u,v,f,l,rfl⟩ := h
  obtain ⟨z,r,p,q,rfl⟩ := g
  exact ⟨_,_,f.add q,l.add p,by ring⟩

lemma Carries.mul (h : Carries w k x y P a) (g : Carries w k x y Q b) :
    Carries w k x y (P.mul Q) (a*b) := by
  obtain ⟨u,v,f,l,rfl⟩ := h
  obtain ⟨z,r,p,q,rfl⟩ := g
  exact ⟨_,_,(f.mul p).add (l.mul q),(f.mul q).add (l.mul p),by ring⟩

inductive Poly where
  | const : ℕ → Poly
  | X
  | Y
  | add : Poly → Poly → Poly
  | sub : Poly → Poly → Poly
  | mul : Poly → Poly → Poly

namespace Poly
instance : Add Poly := ⟨add⟩
instance : Sub Poly := ⟨sub⟩
instance : Mul Poly := ⟨mul⟩
instance (n : ℕ) : OfNat Poly n := ⟨const n⟩

def pow (p : Poly) : ℕ → Poly
  | 0 => 1
  | n+1 => pow p n*p
instance : Pow Poly ℕ := ⟨pow⟩

noncomputable def eval (x y : ℝ) : Poly → ℝ
  | const n => n
  | X => x
  | Y => y
  | add p q => eval x y p + eval x y q
  | sub p q => eval x y p - eval x y q
  | mul p q => eval x y p * eval x y q

def code (w k : ℕ) : Poly → Ink
  | const n => Ink.atom w k 0 0 n
  | X => Ink.atom w k 1 0 1
  | Y => Ink.atom w k 0 1 1
  | add p q => (code w k p).add (code w k q)
  | sub p q => (code w k p).sub (code w k q)
  | mul p q => (code w k p).mul (code w k q)

theorem sound (p : Poly) (w k : ℕ) (x y : ℝ) :
    Carries w k x y (code w k p) (eval x y p) := by
  induction p with
  | const v => simpa only [eval,code,pow_zero,mul_one] using carries_atom w k 0 0 v x y
  | X => simpa only [eval,code,pow_zero,pow_one,Nat.cast_one,one_mul,mul_one]
      using carries_atom w k 1 0 1 x y
  | Y => simpa only [eval,code,pow_zero,pow_one,Nat.cast_one,one_mul,mul_one]
      using carries_atom w k 0 1 1 x y
  | add p q hp hq => exact hp.add hq
  | sub p q hp hq => exact hp.sub hq
  | mul p q hp hq => exact hp.mul hq

def test (w k n : ℕ) (p : Poly) :=
  let t := code w k p
  covers w k n t.hi t.lo

theorem nonneg {p : Poly} (ht : test w k n p=true) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ eval x y p := by
  obtain ⟨s,t,h1,h2,h3⟩ := sound p w k x y
  rw [h3]
  exact sub_nonneg.mpr (h1.compare h2 hx hy ht)

lemma plus (x y : ℝ) (p q : Poly) : eval x y (p+q)=eval x y p+eval x y q := rfl
lemma minus (x y : ℝ) (p q : Poly) : eval x y (p-q)=eval x y p-eval x y q := rfl
lemma times (x y : ℝ) (p q : Poly) : eval x y (p*q)=eval x y p*eval x y q := rfl
lemma lit (x y : ℝ) (n : ℕ) : eval x y (OfNat.ofNat n)=(n:ℝ) := rfl
lemma power (x y : ℝ) (p : Poly) (n : ℕ) : eval x y (p^n)=eval x y p^n := by
  induction n with
  | zero => change ((1:ℕ):ℝ) = _;simp
  | succ n ih =>
    change eval x y (p^n*p)=_
    rw [times,ih,pow_succ]
end Poly

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pack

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

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
noncomputable section
structure Segment where
  small : ℕ
  great : ℕ
  scale : ℕ

def Segment.L (R : Segment) : Segment := ⟨2*R.small,R.small+R.great,2*R.scale⟩
def Segment.R (R : Segment) : Segment := ⟨R.small+R.great,2*R.great,2*R.scale⟩
def Segment.inside (R : Segment) (x : ℝ) : Prop :=
  0 < (R.scale:ℝ) ∧ (R.small:ℝ)<R.scale*x ∧ R.scale*x ≤ (R.great:ℝ)

lemma Segment.split {r : Segment} {x : ℝ} (h : r.inside x) :
    r.L.inside x ∨ r.R.inside x := by
  obtain ⟨h1,h2,h3⟩ := h
  simp only [inside,L,R,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  rcases le_or_gt (2*(r.scale:ℝ)*x) ((r.small:ℝ)+r.great) with h|h
  · exact .inl ⟨by linarith,by linarith,h⟩
  · exact .inr ⟨by linarith,h,by linarith⟩

inductive Coord where
  | prob
  | arm
  | mass
  | gap

lemma Segment.point {r : Segment} {x : ℝ} (h : r.inside x) :
    ∃ v : ℝ, 0≤v ∧ 0<(r.scale:ℝ)*(1+v) ∧
      (r.great:ℝ)+r.small*v=(r.scale:ℝ)*(1+v)*x := by
  obtain ⟨h1,h2,h3⟩ := h
  let v := (r.great-r.scale*x)/(r.scale*x-r.small)
  have hp := sub_pos.mpr h2
  have hv : 0≤v := div_nonneg (sub_nonneg.mpr h3) hp.le
  refine ⟨v,hv,by positivity,?_⟩
  have hh : v*(r.scale*x-r.small) = r.great-r.scale*x := div_mul_cancel₀ _ hp.ne'
  linarith only [hh]
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Cubes
open Pack

/-! Natural encodings for coefficients in three nonnegative variables. -/
structure Size where
  a : ℕ
  b : ℕ
  c : ℕ

def Size.code (d n : Size) := n.a+d.a*(n.b+d.b*n.c)
def Size.volume (d : Size) := d.a*d.b*d.c
def Size.get (d : Size) (i : ℕ) : Size := ⟨i%d.a,(i/d.a)%d.b,(i/d.a)/d.b⟩
def Size.le (p q : Size) := p.a≤q.a ∧ p.b≤q.b ∧ p.c≤q.c
def Size.wide (p q : Size) : Size := ⟨max p.a q.a,max p.b q.b,max p.c q.c⟩
def Size.plus (p q : Size) : Size := ⟨p.a+q.a,p.b+q.b,p.c+q.c⟩
def Size.zero : Size := ⟨0,0,0⟩
def Size.fit (p q : Size) :=
  decide (p.a<q.a) && decide (p.b<q.b) && decide (p.c<q.c)

lemma digit {a b d e : ℕ} (ha : a<d) (hb : b<e) : a+d*b<d*e := by
  have hh := Nat.mul_le_mul_left d hb
  change d*(b+1)≤_ at hh
  rw [Nat.mul_succ] at hh
  omega

variable {p q r d : Size}

lemma Size.code_lt (h : p.fit d=true) : d.code p < d.volume := by
  simp only [fit,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [volume,mul_assoc]
  exact digit h.1.1 (digit h.1.2 h.2)

lemma Size.unpack (h : p.fit d=true) : d.get (d.code p)=p := by
  simp only [fit,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ha,hb⟩,_⟩ := h
  simp only [get,code,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,
    Nat.add_mul_div_left _ _ (Nat.zero_le _ |>.trans_lt ha),Nat.div_eq_of_lt ha,zero_add,
    Nat.mod_eq_of_lt hb,Nat.add_mul_div_left _ _ (Nat.zero_le _ |>.trans_lt hb),
    Nat.div_eq_of_lt hb]

lemma Size.narrow (h : p.le q) (hq : q.fit d=true) : p.fit d=true := by
  simp only [fit,Bool.and_eq_true,decide_eq_true_eq] at *
  exact ⟨⟨h.1.trans_lt hq.1.1,h.2.1.trans_lt hq.1.2⟩,h.2.2.trans_lt hq.2⟩

lemma Size.widen (h : p.le q) (r : Size) : p.le (q.wide r) :=
  ⟨h.1.trans (le_max_left _ _),h.2.1.trans (le_max_left _ _),h.2.2.trans (le_max_left _ _)⟩
lemma Size.widen' (h : p.le q) (r : Size) : p.le (r.wide q) :=
  ⟨h.1.trans (le_max_right _ _),h.2.1.trans (le_max_right _ _),h.2.2.trans (le_max_right _ _)⟩
lemma Size.combine {Q : Size} (h : p.le q) (g : r.le Q) : (p.plus r).le (q.plus Q) :=
  ⟨Nat.add_le_add h.1 g.1,Nat.add_le_add h.2.1 g.2.1,Nat.add_le_add h.2.2 g.2.2⟩
lemma Size.linear (d p q : Size) : d.code (p.plus q) = d.code p+d.code q := by
  unfold code plus
  dsimp only
  ring

structure Point where
  x : ℝ
  y : ℝ
  z : ℝ

noncomputable def Point.val (P : Point) (d : Size) := P.x^d.a*P.y^d.b*P.z^d.c
def Point.nn (P : Point) := 0≤P.x ∧ 0≤P.y ∧ 0≤P.z

lemma Point.product (P : Point) (d e : Size) :
    P.val (d.plus e)=P.val d*P.val e := by
  simp only [val,Size.plus,pow_add]
  ring
lemma Point.positive {P : Point} (h : P.nn) (d : Size) : 0 ≤ P.val d :=
  mul_nonneg (mul_nonneg (pow_nonneg h.1 _) (pow_nonneg h.2.1 _)) (pow_nonneg h.2.2 _)

def Holds (w : ℕ) (D : Size) (P : Point) (d : Size) (A : Word) (v : ℝ) :=
  ∃ (T : Type) (_ : Fintype T) (i : T → Size) (c : T → ℕ),
    (∀ t, (i t).le d) ∧
    A.height = ∑ t, c t ∧
    A.value = ∑ t, c t*base w^(D.code (i t)) ∧
    v = ∑ t, (c t:ℝ)*P.val (i t)

variable {w : ℕ} {D : Size} {P : Point} {A B : Word} {a b : ℝ}

def entry (w : ℕ) (D d : Size) (c : ℕ) : Word :=
  ⟨0,0,c,c*bit ((w+1)*D.code d)⟩

lemma holds_atom (w : ℕ) (D d : Size) (c : ℕ) (P : Point) :
    Holds w D P d (entry w D d c) (c*P.val d) := by
  refine ⟨Unit,inferInstance,fun _ => d,fun _ => c,?_⟩
  simp [entry,Size.le,bit_eq,base_eq,pow_mul]

lemma Holds.add (ha : Holds w D P p A a) (hb : Holds w D P q B b) :
    Holds w D P (p.wide q) (A.plus B) (a+b) := by
  obtain ⟨T,t,i,c,ht,hc,hv,he⟩ := ha
  obtain ⟨U,u,j,d,hu,hd,hw,hf⟩ := hb
  refine ⟨T ⊕ U,inferInstance,Sum.elim i j,Sum.elim c d,?_,?_,?_,?_⟩
  · rintro (v|v)
    · exact Size.widen (ht v) _
    exact Size.widen' (hu v) _
  · simp [Fintype.sum_sum_type,Word.plus,hc,hd]
  · simp [Fintype.sum_sum_type,Word.plus,hv,hw]
  · simp [Fintype.sum_sum_type,he,hf]

lemma Holds.mul (ha : Holds w D P p A a) (hb : Holds w D P q B b) :
    Holds w D P (p.plus q) (A.times B) (a*b) := by
  obtain ⟨T,t,i,c,ht,hc,hv,he⟩ := ha
  obtain ⟨U,u,j,d,hu,hd,hw,hf⟩ := hb
  refine ⟨T × U,inferInstance,fun t => (i t.1).plus (j t.2),fun t => c t.1*d t.2,?_,?_,?_,?_⟩
  · exact fun z => Size.combine (ht z.1) (hu z.2)
  · simp only [Word.times,hc,hd,Finset.sum_mul,Finset.mul_sum,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  · simp only [Word.times,hv,hw,Finset.sum_mul,Finset.mul_sum,Fintype.sum_prod_type,Size.linear,pow_add]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp only [he,hf,Finset.sum_mul,Finset.mul_sum,Fintype.sum_prod_type,Point.product,Nat.cast_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem Holds.decode (ha : Holds w D P d A a) (h : d.fit D=true) :
    Model w D.volume (fun i => P.val (D.get i)) A a := by
  obtain ⟨T,t,i,c,ht,hc,hv,he⟩ := ha
  let I := fun p => D.code (i p)
  have hn (p : T) : I p<D.volume := Size.code_lt (Size.narrow (ht p) h)
  refine ⟨coeff I (fun _ => 0) c 0,?_,?_,?_⟩
  · intro e _
    rw [hc]
    exact Finset.sum_le_sum (fun _ _ => by split;exact le_rfl;exact Nat.zero_le _)
  · simpa only [I,zero_mul,add_zero] using
      hv.trans (to_line (i:=I) (j:=fun _ => 0) (k:=0) (n:=D.volume)
       (fun p => by simpa only [zero_mul,add_zero] using hn p) c)
  · rw [he]
    simp only [coeff,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Finset.sum_mul,ite_mul,zero_mul,add_zero]
    rw [Finset.sum_comm (s:=Finset.range D.volume)]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_ite_eq,if_pos (Finset.mem_range.mpr (hn p))]
    unfold I
    rw [Size.unpack (Size.narrow (ht p) h)]

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Cubes

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Cubes
open Pack

variable {w : ℕ} {D p q : Size} {P : Point} {A B : Ink} {a b : ℝ}

def Print (w : ℕ) (D : Size) (P : Point) (d : Size) (A : Ink) (v : ℝ) :=
  ∃ u t, Holds w D P d A.hi u ∧ Holds w D P d A.lo t ∧ v=u-t

def mono (w : ℕ) (D d : Size) (v : ℕ) : Ink := ⟨entry w D d v,entry w D d 0⟩
def digitInk (w : ℕ) (D : Size) (v : ℕ) := mono w D Size.zero v

lemma print_atom (w : ℕ) (D d : Size) (v : ℕ) (P : Point) :
    Print w D P d (mono w D d v) (v*P.val d) :=
  ⟨_,_,holds_atom w D d v P,holds_atom w D d 0 P,by simp⟩
lemma print_const (w : ℕ) (D : Size) (v : ℕ) (P : Point) :
    Print w D P Size.zero (digitInk w D v) v := by
  simpa only [Size.zero,Point.val,pow_zero,one_mul,mul_one,digitInk] using print_atom w D Size.zero v P

lemma Print.plus (ha : Print w D P p A a) (hb : Print w D P q B b) :
    Print w D P (p.wide q) (A.add B) (a+b) := by
  obtain ⟨u,v,h1,h2,rfl⟩ := ha
  obtain ⟨x,y,h3,h4,rfl⟩ := hb
  exact ⟨_,_,h1.add h3,h2.add h4,by ring⟩

lemma Print.minus (ha : Print w D P p A a) (hb : Print w D P q B b) :
    Print w D P (p.wide q) (A.sub B) (a-b) := by
  obtain ⟨u,v,h1,h2,rfl⟩ := ha
  obtain ⟨x,y,h3,h4,rfl⟩ := hb
  exact ⟨_,_,h1.add h4,h2.add h3,by ring⟩

lemma Print.times (ha : Print w D P p A a) (hb : Print w D P q B b) :
    Print w D P (p.plus q) (A.mul B) (a*b) := by
  obtain ⟨u,v,h1,h2,rfl⟩ := ha
  obtain ⟨x,y,h3,h4,rfl⟩ := hb
  have he : (p.plus q).wide (p.plus q)=p.plus q := by simp [Size.wide]
  have h5 := (h1.mul h3).add (h2.mul h4)
  have h6 := (h1.mul h4).add (h2.mul h3)
  rw [he] at h5 h6
  exact ⟨_,_,h5,h6,by ring⟩

def Size.rep (p : Size) (k : ℕ) : Size := ⟨p.a*k,p.b*k,p.c*k⟩
def iter (w : ℕ) (D : Size) (A : Ink) : ℕ → Ink
  | 0 => digitInk w D 1
  | n+1 => (iter w D A n).mul A

lemma Print.power (ha : Print w D P p A a) (k : ℕ) :
    Print w D P (p.rep k) (iter w D A k) (a^k) := by
  induction k with
  | zero => simpa [Size.rep,Size.zero,iter] using print_const w D 1 P
  | succ k ih =>
    have he : p.rep (k+1)=(p.rep k).plus p := by simp [Size.rep,Size.plus,Nat.mul_succ]
    rw [pow_succ,iter,he]
    exact Print.times ih ha

def accepts (w : ℕ) (D d : Size) (P : Ink) :=
  d.fit D && decide (P.hi.height < bit w) && decide (P.lo.height < bit w) &&
    Pack.accepts w D.volume P.hi.value P.lo.value

theorem Print.nonneg (ha : Print w D P p A a) (h : accepts w D p A=true) (hp : P.nn) :
    0 ≤ a := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hf,hl⟩,hr⟩,hh⟩ := h
  obtain ⟨u,v,h1,h2,rfl⟩ := ha
  exact sub_nonneg.mpr ((h1.decode hf).compare (h2.decode hf)
    (fun _ => Point.positive hp _) hl hr hh)

def X : Size := ⟨1,0,0⟩
def Y : Size := ⟨0,1,0⟩
def Z : Size := ⟨0,0,1⟩

def lin (w : ℕ) (D d : Size) (k l : ℕ) := (digitInk w D k).add (mono w D d l)

lemma print_lin (w : ℕ) (D d : Size) (k l : ℕ) (P : Point) :
    Print w D P d (lin w D d k l) ((k:ℝ)+l*P.val d) := by
  have he : Size.zero.wide d=d := by simp [Size.zero,Size.wide]
  have hh := Print.plus (print_const w D k P) (print_atom w D d l P)
  rw [he] at hh
  exact hh

structure Region where
  x : Petal.Segment
  y : Petal.Segment
  z : Petal.Segment

def bottom (w : ℕ) (D d : Size) (s : Petal.Segment) := lin w D d s.scale s.scale
def top (w : ℕ) (D d : Size) (s : Petal.Segment) := lin w D d s.great s.small

noncomputable def denom (s : Petal.Segment) (v : ℝ) := s.scale+s.scale*v
noncomputable def numer (s : Petal.Segment) (v : ℝ) := s.great+s.small*v
noncomputable def poles (B : Region) (P : Point) : Point :=
  ⟨denom B.x P.x,denom B.y P.y,denom B.z P.z⟩

def pad (w : ℕ) (D : Size) (B : Region) (p : Size) :=
  ((iter w D (bottom w D X B.x) p.a).mul (iter w D (bottom w D Y B.y) p.b)).mul
    (iter w D (bottom w D Z B.z) p.c)

lemma print_pad (w : ℕ) (D : Size) (B : Region) (p : Size) (P : Point) :
    Print w D P p (pad w D B p) ((poles B P).val p) := by
  have h1 := Print.power (print_lin w D X B.x.scale B.x.scale P) p.a
  have h2 := Print.power (print_lin w D Y B.y.scale B.y.scale P) p.b
  have h3 := Print.power (print_lin w D Z B.z.scale B.z.scale P) p.c
  have h4 := Print.times (Print.times h1 h2) h3
  simpa [poles,Point.val,pad,bottom,Size.plus,Size.rep,denom,X,Y,Z] using h4

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Cubes

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Cubes
open Pack

inductive Law where
  | num : ℕ → Law
  | left
  | middle
  | right
  | add : Law → Law → Law
  | sub : Law → Law → Law
  | mul : Law → Law → Law
  | pow : Law → ℕ → Law

namespace Law
instance : Add Law := ⟨add⟩
instance : Sub Law := ⟨sub⟩
instance : Mul Law := ⟨mul⟩
instance : Pow Law ℕ := ⟨pow⟩
instance (n : ℕ) : OfNat Law n := ⟨num n⟩

def degree : Law → Size
  | num _ => Size.zero
  | left => X
  | middle => Y
  | right => Z
  | add p q => p.degree.wide q.degree
  | sub p q => p.degree.wide q.degree
  | mul p q => p.degree.plus q.degree
  | pow p n => p.degree.rep n

def SizePad (p q : Size) : Size := ⟨q.a-p.a,q.b-p.b,q.c-p.c⟩

def code (w : ℕ) (D : Size) (B : Region) : Law → Ink
  | num k => digitInk w D k
  | left => top w D X B.x
  | middle => top w D Y B.y
  | right => top w D Z B.z
  | add p q =>
    ((code w D B p).mul (pad w D B (SizePad p.degree q.degree))).add
      ((code w D B q).mul (pad w D B (SizePad q.degree p.degree)))
  | sub p q =>
    ((code w D B p).mul (pad w D B (SizePad p.degree q.degree))).sub
      ((code w D B q).mul (pad w D B (SizePad q.degree p.degree)))
  | mul p q => (code w D B p).mul (code w D B q)
  | pow p n => iter w D (code w D B p) n

noncomputable def eval (p : Point) : Law → ℝ
  | num k => k
  | left => p.x
  | middle => p.y
  | right => p.z
  | add f g => eval p f + eval p g
  | sub f g => eval p f - eval p g
  | mul f g => eval p f * eval p g
  | pow f n => (eval p f)^n

lemma grow (p q : Size) : p.plus (SizePad p q)=p.wide q := by
  simp only [Size.plus,SizePad,Size.wide]
  congr 1 <;> omega

lemma grow_rev (p q : Size) : q.plus (SizePad q p)=p.wide q := by
  simp [grow,Size.wide,max_comm]
lemma stable (p : Size) : p.wide p=p := by simp [Size.wide]

lemma stretch {w : ℕ} {D : Size} {P R : Point} {p q : Law} {B : Region}
    (h : Print w D P p.degree (code w D B p) ((poles B P).val p.degree*eval R p)) :
    Print w D P (p.degree.wide q.degree)
      ((code w D B p).mul (pad w D B (SizePad p.degree q.degree)))
      ((poles B P).val (p.degree.wide q.degree)*eval R p) := by
  have he := Print.times h (print_pad w D B (SizePad p.degree q.degree) P)
  rw [mul_right_comm,←Point.product,grow] at he
  exact he

lemma symmetry (p q : Size) : p.wide q=q.wide p := by simp [Size.wide,max_comm]

def At (B : Region) (P R : Point) :=
  numer B.x P.x=denom B.x P.x*R.x ∧ numer B.y P.y=denom B.y P.y*R.y ∧
    numer B.z P.z=denom B.z P.z*R.z

lemma val_rep (P : Point) (d : Size) (n : ℕ) : P.val (d.rep n)=P.val d^n := by
  simp only [Point.val,Size.rep,pow_mul,mul_pow]

theorem sound (w : ℕ) (D : Size) {P R : Point} {B : Region} (h : At B P R) (p : Law) :
    Print w D P p.degree (code w D B p) ((poles B P).val p.degree*eval R p) := by
  induction p with
  | num k =>
    simpa only [Point.val,pow_zero,one_mul,Size.zero,degree,eval,code] using print_const w D k P
  | left =>
    have h1 := print_lin w D X B.x.great B.x.small P
    simp only [Point.val,X,pow_zero,pow_one,mul_one] at h1
    simpa [degree,code,eval,Point.val,poles,top,X,←h.1,numer] using h1
  | middle =>
    have h1 := print_lin w D Y B.y.great B.y.small P
    simp only [Point.val,Y,pow_zero,pow_one,mul_one,one_mul] at h1
    simpa [degree,code,eval,Point.val,poles,top,Y,←h.2.1,numer] using h1
  | right =>
    have h1 := print_lin w D Z B.z.great B.z.small P
    simp only [Point.val,Z,pow_zero,pow_one,one_mul] at h1
    simpa [degree,code,eval,Point.val,poles,top,Z,←h.2.2,numer] using h1
  | add p q hp hq =>
    have h1 := stretch (q:=q) hp
    have h2 := stretch (q:=p) hq
    rw [symmetry q.degree p.degree] at h2
    have he := Print.plus h1 h2
    rw [stable,←mul_add] at he
    exact he
  | sub p q hp hq =>
    have h1 := stretch (q:=q) hp
    have h2 := stretch (q:=p) hq
    rw [symmetry q.degree p.degree] at h2
    have he := Print.minus h1 h2
    rw [stable,←mul_sub] at he
    exact he
  | mul p q hp hq =>
    rw [degree,eval,Point.product,mul_mul_mul_comm]
    exact Print.times hp hq
  | pow p n hp =>
    rw [degree,eval,val_rep,←mul_pow]
    exact Print.power hp n

def cap (p : Size) := Size.mk (p.a+1) (p.b+1) (p.c+1)
def test (w : ℕ) (B : Region) (p : Law) :=
  accepts w (cap p.degree) p.degree (code w (cap p.degree) B p)

def on (B : Region) (P : Point) :=
  B.x.inside P.x ∧ B.y.inside P.y ∧ B.z.inside P.z

theorem nonneg {w : ℕ} {B : Region} {p : Law} {R : Point}
    (h : on B R) (ht : test w B p=true) : 0 ≤ eval R p := by
  obtain ⟨x,hx,hx',h1⟩ := Petal.Segment.point h.1
  obtain ⟨y,hy,hy',h2⟩ := Petal.Segment.point h.2.1
  obtain ⟨z,hz,hz',h3⟩ := Petal.Segment.point h.2.2
  let P := Point.mk x y z
  have ha : At B P R := by
    simp only [At,P,numer,denom]
    exact ⟨by linarith only [h1],by linarith only [h2],by linarith only [h3]⟩
  have he := Print.nonneg (sound w (cap p.degree) ha p) ht ⟨hx,hy,hz⟩
  have hp : 0 < (poles B P).val p.degree := by
    simp only [Point.val,poles,P,denom]
    rw [mul_add,mul_one] at hx' hy' hz'
    positivity
  exact nonneg_of_mul_nonneg_right he hp

lemma plus (p : Point) (a b : Law) : eval p (a+b)=eval p a+eval p b := rfl
lemma minus (p : Point) (a b : Law) : eval p (a-b)=eval p a-eval p b := rfl
lemma times (p : Point) (a b : Law) : eval p (a*b)=eval p a*eval p b := rfl
lemma power (p : Point) (a : Law) (n : ℕ) : eval p (a^n)=eval p a^n := rfl
lemma lit (p : Point) (n : ℕ) : eval p (OfNat.ofNat n)=(n:ℝ) := rfl
end Law

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Cubes


namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
open Cubes
def shift (B : Region) (coord : Petal.Coord) (side : Bool) : Region :=
  let g := if side then Petal.Segment.R else Petal.Segment.L
  match coord with
  | .prob => {B with x:=g B.x}
  | .arm => {B with y:=g B.y}
  | _ => {B with z:=g B.z}

variable {B : Region}
lemma split (P : Point) (h : Law.on B P) (d : Petal.Coord) :
    Law.on (shift B d false) P ∨ Law.on (shift B d true) P := by
  obtain ⟨h1,h2,h3⟩ := h
  cases d
  · exact (Petal.Segment.split h1).imp (fun h => ⟨h,h2,h3⟩) (fun h => ⟨h,h2,h3⟩)
  · exact (Petal.Segment.split h2).imp (fun h => ⟨h1,h,h3⟩) (fun h => ⟨h1,h,h3⟩)
  · exact (Petal.Segment.split h3).imp (fun h => ⟨h1,h2,h⟩) (fun h => ⟨h1,h2,h⟩)
  · exact (Petal.Segment.split h3).imp (fun h => ⟨h1,h2,h⟩) (fun h => ⟨h1,h2,h⟩)

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel



open Cubes Cubes.Law

inductive Grid (α : Type) where
  | leaf : α → Grid α
  | split : Petal.Coord → Grid α → Grid α → Grid α

def runGrid {α : Type} (testAt : Region → α → Bool) (B : Region) : Grid α → Bool
  | .leaf a => testAt B a
  | .split d l r => runGrid testAt (Porch.shift B d false) l &&
      runGrid testAt (Porch.shift B d true) r

lemma cover {α : Type} {testAt : Region → α → Bool} {B : Region} {P : Point} {G : Grid α}
    (ha : Law.on B P) (hc : runGrid testAt B G = true) :
    ∃ (C : Region) (a : α), Law.on C P ∧ testAt C a=true := by
  induction G generalizing B with
  | leaf a => exact ⟨B,a,ha,hc⟩
  | split d l r hl hr =>
    rw [runGrid,Bool.and_eq_true] at hc
    exact (Porch.split _ ha d).elim (fun u => hl u hc.1) (fun u => hr u hc.2)

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
