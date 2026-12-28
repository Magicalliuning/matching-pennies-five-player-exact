import PackJoin
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pack

def Extends (w n : ℕ) (X : ℕ → ℝ) (P : Ink) (a : ℝ) :=
  ∃ u v, Model w n X P.hi u ∧ Model w n X P.lo v ∧ a=u-v

def fine (k n : ℕ) (P : Ink) :=
  decide (P.hi.dx<k) && decide (P.hi.dx+k*P.hi.dy<n) &&
  decide (P.lo.dx<k) && decide (P.lo.dx+k*P.lo.dy<n)

variable {w k n m : ℕ} {x y a b : ℝ} {P Q : Ink} {X Y : ℕ → ℝ}
lemma Carries.extend (hp : Carries w k x y P a) (h : fine k n P=true) :
    Extends w n (row k x y) P a := by
  obtain ⟨u,v,h1,h2,rfl⟩ := hp
  simp only [fine,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨e,f⟩,g⟩,i⟩ := h
  exact ⟨u,v,h1.model e f,h2.model g i,rfl⟩

lemma Extends.mul (hp : Extends w n X P a) (hq : Extends (next w n) m Y Q b)
    (hn : 0 < n) :
    Extends w (n*m) (join n X Y) (P.mul Q) (a*b) := by
  obtain ⟨u,v,h1,h2,rfl⟩ := hp
  obtain ⟨r,s,h3,h4,rfl⟩ := hq
  exact ⟨_,_,(Model.times hn h1 h3).add (Model.times hn h2 h4),
    (Model.times hn h1 h4).add (Model.times hn h2 h3),by ring⟩

lemma Extends.sub (hp : Extends w n X P a) (hq : Extends w n X Q b) :
    Extends w n X (P.sub Q) (a-b) := by
  obtain ⟨u,v,h1,h2,rfl⟩ := hp
  obtain ⟨r,s,h3,h4,rfl⟩ := hq
  exact ⟨_,_,h1.add h4,h2.add h3,by ring⟩

structure Format where
  width : ℕ
  p : ℕ
  sizeL : ℕ
  q : ℕ
  sizeR : ℕ

inductive Tensor where
  | term : Poly → Poly → Tensor
  | sub : Tensor → Tensor → Tensor

namespace Tensor
instance : Sub Tensor := ⟨sub⟩

def code (d : Format) : Tensor → Ink
  | term f g => (Poly.code d.width d.p f).mul (Poly.code (next d.width d.sizeL) d.q g)
  | sub a b => (code d a).sub (code d b)

def ok (d : Format) : Tensor → Bool
  | term f g => fine d.p d.sizeL (Poly.code d.width d.p f) &&
      fine d.q d.sizeR (Poly.code (next d.width d.sizeL) d.q g)
  | sub a b => ok d a && ok d b

noncomputable def eval (x y u v : ℝ) : Tensor → ℝ
  | term f g => Poly.eval x y f * Poly.eval u v g
  | sub a b => eval x y u v a - eval x y u v b

def test (d : Format) (t : Tensor) : Bool :=
  let c := code d t
  decide (0 < d.sizeL) && ok d t && decide (c.hi.height < bit d.width) &&
    decide (c.lo.height < bit d.width) &&
    accepts d.width (d.sizeL*d.sizeR) c.hi.value c.lo.value

lemma sound {d : Format} {t : Tensor} (hn : 0 < d.sizeL)
    (h : ok d t=true) (x y u v : ℝ) :
    Extends d.width (d.sizeL*d.sizeR)
      (join d.sizeL (row d.p x y) (row d.q u v)) (code d t) (eval x y u v t) := by
  induction t with
  | term f g =>
    rw [ok,Bool.and_eq_true] at h
    exact ((Poly.sound f _ _ x y).extend h.1).mul
      ((Poly.sound g _ _ u v).extend h.2) hn
  | sub a b ha hb =>
    rw [ok,Bool.and_eq_true] at h
    exact (ha h.1).sub (hb h.2)

theorem nonneg {d : Format} {t : Tensor} {u v : ℝ} (ht : test d t=true)
    (hx : 0≤x) (hy : 0≤y) (hu : 0≤u) (hv : 0≤v) : 0 ≤ eval x y u v t := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨hn,h⟩,h1⟩,h2⟩,h3⟩ := ht
  obtain ⟨a,b,ha,hb,he⟩ := sound hn h x y u v
  rw [he]
  exact sub_nonneg.mpr (ha.compare hb (fun i => by unfold join row;positivity) h1 h2 h3)

lemma minus (x y u v : ℝ) (a b : Tensor) :
    eval x y u v (a-b)=eval x y u v a - eval x y u v b := rfl
end Tensor

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pack
