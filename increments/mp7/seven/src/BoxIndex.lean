import TwoHighCore
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.FourDim
open Pack

/-! Natural encodings for coefficients in four nonnegative variables. -/
structure Size where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def Size.code (d n : Size) := n.a+d.a*(n.b+d.b*(n.c+d.c*n.d))
def Size.volume (d : Size) := d.a*(d.b*(d.c*d.d))
def Size.get (d : Size) (i : ℕ) : Size := ⟨i%d.a,(i/d.a)%d.b,((i/d.a)/d.b)%d.c,((i/d.a)/d.b)/d.c⟩
def Size.le (p q : Size) := p.a≤q.a ∧ p.b≤q.b ∧ p.c≤q.c ∧ p.d≤q.d
def Size.wide (p q : Size) : Size := ⟨max p.a q.a,max p.b q.b,max p.c q.c,max p.d q.d⟩
def Size.plus (p q : Size) : Size := ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d⟩
def Size.zero : Size := ⟨0,0,0,0⟩
def Size.fit (p q : Size) :=
  decide (p.a<q.a) && decide (p.b<q.b) && decide (p.c<q.c) && decide (p.d<q.d)

lemma digit {a b d e : ℕ} (ha : a<d) (hb : b<e) : a+d*b<d*e := by
  have hh := Nat.mul_le_mul_left d hb
  change d*(b+1)≤_ at hh
  rw [Nat.mul_succ] at hh
  omega

variable {p q r d : Size}

lemma Size.code_lt (h : p.fit d=true) : d.code p < d.volume := by
  simp only [fit,Bool.and_eq_true,decide_eq_true_eq] at h
  exact digit h.1.1.1 (digit h.1.1.2 (digit h.1.2 h.2))

lemma Size.unpack (h : p.fit d=true) : d.get (d.code p)=p := by
  simp only [fit,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,_⟩ := h
  simp only [get,code,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,
    Nat.add_mul_div_left _ _ (Nat.zero_le _ |>.trans_lt ha),Nat.div_eq_of_lt ha,zero_add,
    Nat.mod_eq_of_lt hb,Nat.add_mul_div_left _ _ (Nat.zero_le _ |>.trans_lt hb),
    Nat.div_eq_of_lt hb,Nat.mod_eq_of_lt hc,
    Nat.add_mul_div_left _ _ (Nat.zero_le _ |>.trans_lt hc),Nat.div_eq_of_lt hc]

lemma Size.narrow (h : p.le q) (hq : q.fit d=true) : p.fit d=true := by
  simp only [fit,Bool.and_eq_true,decide_eq_true_eq] at *
  exact ⟨⟨⟨h.1.trans_lt hq.1.1.1,h.2.1.trans_lt hq.1.1.2⟩,h.2.2.1.trans_lt hq.1.2⟩,
    h.2.2.2.trans_lt hq.2⟩

lemma Size.widen (h : p.le q) (r : Size) : p.le (q.wide r) :=
  ⟨h.1.trans (le_max_left _ _),h.2.1.trans (le_max_left _ _),h.2.2.1.trans (le_max_left _ _),
    h.2.2.2.trans (le_max_left _ _)⟩
lemma Size.widen' (h : p.le q) (r : Size) : p.le (r.wide q) :=
  ⟨h.1.trans (le_max_right _ _),h.2.1.trans (le_max_right _ _),h.2.2.1.trans (le_max_right _ _),
    h.2.2.2.trans (le_max_right _ _)⟩
lemma Size.combine {Q : Size} (h : p.le q) (g : r.le Q) : (p.plus r).le (q.plus Q) :=
  ⟨Nat.add_le_add h.1 g.1,Nat.add_le_add h.2.1 g.2.1,Nat.add_le_add h.2.2.1 g.2.2.1,
    Nat.add_le_add h.2.2.2 g.2.2.2⟩
lemma Size.linear (d p q : Size) : d.code (p.plus q) = d.code p+d.code q := by
  unfold code plus
  dsimp only
  ring

structure Point where
  x : ℝ
  y : ℝ
  z : ℝ
  u : ℝ

noncomputable def Point.val (P : Point) (d : Size) := P.x^d.a*P.y^d.b*P.z^d.c*P.u^d.d
def Point.nn (P : Point) := 0≤P.x ∧ 0≤P.y ∧ 0≤P.z ∧ 0≤P.u

lemma Point.product (P : Point) (d e : Size) :
    P.val (d.plus e)=P.val d*P.val e := by
  simp only [val,Size.plus,pow_add]
  ring
lemma Point.positive {P : Point} (h : P.nn) (d : Size) : 0 ≤ P.val d :=
  mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h.1 _) (pow_nonneg h.2.1 _))
    (pow_nonneg h.2.2.1 _)) (pow_nonneg h.2.2.2 _)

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

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.FourDim

