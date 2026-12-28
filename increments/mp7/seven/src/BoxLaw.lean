import BoxInk
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.FourDim
open Pack

inductive Law where
  | num : ℕ → Law
  | left
  | middle
  | right
  | extra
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
  | extra => U
  | add p q => p.degree.wide q.degree
  | sub p q => p.degree.wide q.degree
  | mul p q => p.degree.plus q.degree
  | pow p n => p.degree.rep n

def SizePad (p q : Size) : Size := ⟨q.a-p.a,q.b-p.b,q.c-p.c,q.d-p.d⟩

def code (w : ℕ) (D : Size) (B : Region) : Law → Ink
  | num k => digitInk w D k
  | left => top w D X B.x
  | middle => top w D Y B.y
  | right => top w D Z B.z
  | extra => top w D U B.u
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
  | extra => p.u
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
    numer B.z P.z=denom B.z P.z*R.z ∧ numer B.u P.u=denom B.u P.u*R.u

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
    simp only [Point.val,Z,pow_zero,pow_one,one_mul,mul_one] at h1
    simpa [degree,code,eval,Point.val,poles,top,Z,←h.2.2.1,numer] using h1
  | extra =>
    have h1 := print_lin w D U B.u.great B.u.small P
    simp only [Point.val,U,pow_zero,pow_one,one_mul] at h1
    simpa [degree,code,eval,Point.val,poles,top,U,←h.2.2.2,numer] using h1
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

def cap (p : Size) := Size.mk (p.a+1) (p.b+1) (p.c+1) (p.d+1)
def test (w : ℕ) (B : Region) (p : Law) :=
  accepts w (cap p.degree) p.degree (code w (cap p.degree) B p)

def on (B : Region) (P : Point) :=
  B.x.inside P.x ∧ B.y.inside P.y ∧ B.z.inside P.z ∧ B.u.inside P.u

theorem nonneg {w : ℕ} {B : Region} {p : Law} {R : Point}
    (h : on B R) (ht : test w B p=true) : 0 ≤ eval R p := by
  obtain ⟨x,hx,hx',h1⟩ := Petal.Segment.point h.1
  obtain ⟨y,hy,hy',h2⟩ := Petal.Segment.point h.2.1
  obtain ⟨z,hz,hz',h3⟩ := Petal.Segment.point h.2.2.1
  obtain ⟨u,hu,hu',h4⟩ := Petal.Segment.point h.2.2.2
  let P := Point.mk x y z u
  have ha : At B P R := by
    simp only [At,P,numer,denom]
    exact ⟨by linarith only [h1],by linarith only [h2],by linarith only [h3],by linarith only [h4]⟩
  have he := Print.nonneg (sound w (cap p.degree) ha p) ht ⟨hx,hy,hz,hu⟩
  have hp : 0 < (poles B P).val p.degree := by
    simp only [Point.val,poles,P,denom]
    rw [mul_add,mul_one] at hx' hy' hz' hu'
    positivity
  exact nonneg_of_mul_nonneg_right he hp

lemma plus (p : Point) (a b : Law) : eval p (a+b)=eval p a+eval p b := rfl
lemma minus (p : Point) (a b : Law) : eval p (a-b)=eval p a-eval p b := rfl
lemma times (p : Point) (a b : Law) : eval p (a*b)=eval p a*eval p b := rfl
lemma power (p : Point) (a : Law) (n : ℕ) : eval p (a^n)=eval p a^n := rfl
lemma lit (p : Point) (n : ℕ) : eval p (OfNat.ofNat n)=(n:ℝ) := rfl
end Law

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.FourDim

