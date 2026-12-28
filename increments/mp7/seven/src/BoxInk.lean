import BoxIndex
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.FourDim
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

def Size.rep (p : Size) (k : ℕ) : Size := ⟨p.a*k,p.b*k,p.c*k,p.d*k⟩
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

def X : Size := ⟨1,0,0,0⟩
def Y : Size := ⟨0,1,0,0⟩
def Z : Size := ⟨0,0,1,0⟩
def U : Size := ⟨0,0,0,1⟩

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
  u : Petal.Segment

def bottom (w : ℕ) (D d : Size) (s : Petal.Segment) := lin w D d s.scale s.scale
def top (w : ℕ) (D d : Size) (s : Petal.Segment) := lin w D d s.great s.small

noncomputable def denom (s : Petal.Segment) (v : ℝ) := s.scale+s.scale*v
noncomputable def numer (s : Petal.Segment) (v : ℝ) := s.great+s.small*v
noncomputable def poles (B : Region) (P : Point) : Point :=
  ⟨denom B.x P.x,denom B.y P.y,denom B.z P.z,denom B.u P.u⟩

def pad (w : ℕ) (D : Size) (B : Region) (p : Size) :=
  (((iter w D (bottom w D X B.x) p.a).mul (iter w D (bottom w D Y B.y) p.b)).mul
    (iter w D (bottom w D Z B.z) p.c)).mul (iter w D (bottom w D U B.u) p.d)

lemma print_pad (w : ℕ) (D : Size) (B : Region) (p : Size) (P : Point) :
    Print w D P p (pad w D B p) ((poles B P).val p) := by
  have h1 := Print.power (print_lin w D X B.x.scale B.x.scale P) p.a
  have h2 := Print.power (print_lin w D Y B.y.scale B.y.scale P) p.b
  have h3 := Print.power (print_lin w D Z B.z.scale B.z.scale P) p.c
  have hu := Print.power (print_lin w D U B.u.scale B.u.scale P) p.d
  have h4 := Print.times (Print.times (Print.times h1 h2) h3) hu
  simpa [poles,Point.val,pad,bottom,Size.plus,Size.rep,denom,X,Y,Z,U] using h4

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.FourDim

