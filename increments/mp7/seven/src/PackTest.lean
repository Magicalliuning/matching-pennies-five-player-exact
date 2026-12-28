import PackWord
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
