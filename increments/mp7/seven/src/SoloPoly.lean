import SoloCurve
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

open Pack
open Pack.Poly

def scoreGate (k L t u : ℝ) :=
  4096*(L^2-(1-L)*(t+u)^2)-L^2*(8*k*(t+u)+k^2*t*u)^2
def firstGate (k L t u : ℝ) :=
  (619:ℝ)^2*729*k^2-1000000*1024*(1-L)^2*mark k L t*mark k L u

def hiNum (k L u : ℝ) (hard : Bool) :=
  if hard then (L-u^2)*(8+k*u)^2 else mark k L u^3
def hiDen (k L u : ℝ) (hard : Bool) :=
  if hard then 64*L else 432*k*L*u^2

def lastGate (k L t u : ℝ) (hard : Bool) :=
  619^2*(64+(16*k+k^2)*L)^2*hiDen k L u hard*(432*k*L*t^2) -
    1000000*4096*64*(1-L)^2*(finalJ L t u)^2*hiNum k L u hard*mark k L t^3

structure Figures (k L t u : ℝ) (hard : Bool) : Prop where
  corr : 0 ≤ scoreGate k L t u
  head : 0 ≤ firstGate k L t u
  back : 0 ≤ lastGate k L t u hard

def calcScore (k d l t u : Poly) :=
  4096*(d^4*l^2-d^3*(d-l)*(t+u)^2)-l^2*(8*k*d*(t+u)+k^2*t*u)^2
def calcFirst (k d l t u : Poly) :=
  (619:Poly)^2*729*k^2*d^4-(1000000:Poly)*1024*(d-l)^2*(8*t+k*l)*(8*u+k*l)
def calcLast (k d l t u g₀ : Poly) (hard : Bool) :=
  let f := if hard then (l*d-u^2)*(8*d+k*u)^2 else (8*u+k*l)^3
  let g := if hard then 64*l*d^3 else 432*k*l*u^2
  (619:Poly)^2*d^4*(64*d+(16*k+k^2)*l)^2*g*(432*k*l*t^2)-
    (1000000:Poly)*4096*64*(d-l)^2*(l^2-(d-l)*g₀)^2*f*(8*t+k*l)^3

def check (k : ℕ) (d l t u g₀ : Poly) (hard : Bool) :=
  Poly.test 350 7 49 (calcScore (const k) d l t u) &&
    Poly.test 350 5 25 (calcFirst (const k) d l t u) &&
    Poly.test 350 14 196 (calcLast (const k) d l t u g₀ hard)

variable {d l T U P : Poly} {x y t u L : ℝ} {k : ℕ} {hard : Bool}

set_option maxHeartbeats 1000000 in
lemma calc_truth (hx : 0≤x) (hy : 0≤y) (hd : 0 < eval x y d)
    (hl : eval x y l=eval x y d*L) (ht : eval x y T=eval x y d*t)
    (hu : eval x y U=eval x y d*u) (hp : eval x y P=eval x y d*(t*u))
    (h : check k d l T U P hard=true) : Figures (k:ℝ) L t u hard := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨ha,hb⟩,hc⟩ := h
  have h1 := Poly.nonneg ha hx hy
  have h2 := Poly.nonneg hb hx hy
  have h3 := Poly.nonneg hc hx hy
  refine ⟨?_,?_,?_⟩
  · have he : eval x y (calcScore (const k) d l T U)=(eval x y d)^6*scoreGate k L t u := by
      simp only [calcScore,scoreGate,Poly.minus,Poly.power,
        eval,Nat.cast_ofNat,hl,ht,hu]
      ring
    rw [he] at h1
    exact nonneg_of_mul_nonneg_right h1 (pow_pos hd _)
  · have he : eval x y (calcFirst (const k) d l T U)=(eval x y d)^4*firstGate k L t u := by
      simp only [calcFirst,firstGate,mark,Poly.minus,Poly.power,
        eval,Nat.cast_ofNat,hl,ht,hu]
      ring
    rw [he] at h2
    exact nonneg_of_mul_nonneg_right h2 (pow_pos hd _)
  · have he : eval x y (calcLast (const k) d l T U P hard)=
        (eval x y d)^(if hard then 13 else 12 : ℕ)*lastGate k L t u hard := by
      cases hard <;>
        simp only [calcLast,lastGate,hiDen,hiNum,mark,finalJ,Bool.false_eq_true,↓reduceIte,
          Poly.minus,Poly.power,eval,Nat.cast_ofNat,hl,ht,hu,hp] <;>
        ring
    rw [he] at h3
    exact nonneg_of_mul_nonneg_right h3 (pow_pos hd _)

structure Tile where
  ts : Petal.Segment
  us : Petal.Segment

def Tile.has (B : Tile) (t u : ℝ) := B.ts.inside t ∧ B.us.inside u

def Tile.ready (B : Tile) (k : ℕ) (hard : Bool) : Bool :=
  let d := B.ts.den X * B.us.den Y
  let v := B.ts.num X * B.us.den Y
  let w := B.ts.den X * B.us.num Y
  let p := B.ts.num X * B.us.num Y
  check k d (v+w-p) v w p hard

lemma tile_check {B : Tile} (hb : B.has t u) (h : B.ready k hard=true) :
    Figures k (rim t u) t u hard := by
  obtain ⟨x,hx,hx',h1⟩ := Petal.Segment.point hb.1
  obtain ⟨y,hy,hy',h2⟩ := Petal.Segment.point hb.2
  have he : eval x y (B.ts.num X)=eval x y (B.ts.den X)*t := by
    simpa only [Petal.Segment.num,Petal.Segment.den,eval,Poly.plus,Poly.times,Poly.lit,Nat.cast_one]
      using h1
  have hf : eval x y (B.us.num Y)=eval x y (B.us.den Y)*u := by
    simpa only [Petal.Segment.num,Petal.Segment.den,eval,Poly.plus,Poly.times,Poly.lit,Nat.cast_one]
      using h2
  unfold Tile.ready at h
  apply calc_truth hx hy _ _ _ _ _ h
  · simp only [Petal.Segment.den,eval,Nat.cast_one]
    exact mul_pos hx' hy'
  all_goals
    simp only [Poly.minus,Poly.plus,Poly.times,he,hf,rim]
    ring

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
