import WedgeIndep
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
open Wedge
noncomputable section

def Wedge.Signal.form (s : Signal) (g : Bool → ℝ) :=
  s.a*(bern s.p g)^2 + s.m*(s.p*g true)^2

lemma Wedge.Signal.quadratic (s : Signal) (hs : 0 < s.mean) (g : Bool → ℝ) :
    s.form g ≤ s.op * bern s.p (fun x => (g x)^2) := by
  have h0 := hs
  have hid : s.mean * (s.mean * bern s.p (fun x => (g x)^2) - s.form g) -
      s.cost*s.a * bern s.p (fun x => (g x)^2) =
      s.p*(1-s.p)*((s.a*(g false - g true)+s.p*s.m*g false)^2 +
        s.p*(1-s.p)*s.m^2*(g false)^2) := by
    unfold Signal.form Signal.cost Signal.mean bern
    ring
  have hq := mul_nonneg s.hp.1 (sub_nonneg.mpr s.hp.2)
  have he := mul_nonneg hq (add_nonneg (sq_nonneg (s.a*(g false-g true)+s.p*s.m*g false))
    (mul_nonneg (mul_nonneg hq (sq_nonneg s.m)) (sq_nonneg (g false))))
  unfold Signal.op
  field_simp
  linarith only [he,hid]

lemma Wedge.Signal.flat (s : Signal) {g : Bool → ℝ} {r : ℝ} (_hr : 0 ≤ r)
    (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) r) :
    s.form g ≤ r^2*s.U := by
  have hu : bern s.p g ≤ r := by
    unfold bern
    linarith only [mul_le_mul_of_nonneg_left (hg true).2 s.hp.1,
      mul_le_mul_of_nonneg_left (hg false).2 (sub_nonneg.mpr s.hp.2)]
  have hl : 0 ≤ bern s.p g :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr s.hp.2) (hg false).1) (mul_nonneg s.hp.1 (hg true).1)
  unfold Signal.form Signal.U
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hu 2) s.ha,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hg true).1 (hg true).2 2)
      (mul_nonneg s.hm (sq_nonneg s.p))]

lemma avg_left_row {t : Tab} (p : Bias) (ht : Admissible t) (i : Player) (d : Axis)
    (b : Bool) (g : Bool → ℝ) :
    avg p (fun u => (bern (prob (p d) b) (fun x => responseAt t i d b u x * g x))^2) =
      (sig p ht i d b).form g := by
  rw [status_sum p ht i d b (fun X => (bern (prob (p d) b) (fun x => X x * g x))^2)]
  unfold Signal.form
  simp only [constLine,bern,flag,Bool.false_eq_true,↓reduceIte,one_mul,zero_mul,mul_zero,
    add_zero,zero_add,zero_pow (by decide : 2 ≠ 0)]
  rfl

lemma avg_right_row {t : Tab} (p : Bias) (ht : Admissible t) (i : Player) (d : Axis) (b : Bool) :
    avg p (fun u => (bern (prob (p d) b) (responseAt t i d b u))^2) =
      (sig p ht i d b).U := by
  rw [status_sum p ht i d b (fun X => (bern (prob (p d) b) X)^2)]
  rw [show bern (prob (p d) b) (constLine 1) = 1 from bern_const _ _,
    show bern (prob (p d) b) (constLine 0) = 0 from bern_const _ _,
    show bern (prob (p d) b) flag = prob (p d) b by simp [flag,bern]]
  unfold Signal.U
  change _ = _ + (prob (p d) b)^2 * _
  ring

lemma avg_response_true {t : Tab} (p : Bias) (ht : Admissible t) (i : Player) (d : Axis)
    (b : Bool) :
    avg p (fun u => (responseAt t i d b u true)^2) = 1-(sig p ht i d b).c := by
  have he : avg p (fun u => (responseAt t i d b u true)^2) = avg p (reply t i d b b) := by
    congr 1
    funext u
    unfold responseAt
    rw [show dye b true=b by cases b <;> rfl]
    rcases reply_bool ht i d b b u with h|h <;> norm_num [h]
  rw [he,reply_flip]
  rfl

namespace Triangle
variable (r : Triangle) {t : Tab} (ht : Admissible t) (p : Bias) (b : Bool)

def mid (t : Tab) (b : Bool) (v : Roll) (x y : Bool) := flag (r.rowJ t b v x y)

include ht in
lemma mid_avg (F : (Bool → ℝ) → ℝ) :
    avg p (fun v => bern (prob (p r.e) b) (fun x => F (r.mid t b v x))) =
      avg p (fun v => F (responseAt t r.j r.f b v)) := by
  have hn : ∀ x, Ignores (fun v => F (r.mid t b v x)) r.e := by
    intro x v u hv
    have he : r.rowJ t b v = r.rowJ t b u := r.fixed_row b r.internal_edges.2.1 hv
    dsimp only
    congr 1
    funext y
    simp only [mid,he]
  rw [← integrate_bit (d:=r.e) p b (fun x v => F (r.mid t b v x)) hn]
  congr 1
  funext v
  congr 1
  funext y
  exact r.row_first ht b r.distinct.2.1 r.as_two.2.1 r.internal_edges.2.2 v y

def midline (t : Tab) (p : Bias) (b : Bool) (C : Bool → ℝ) (v : Roll) (x : Bool) :=
  bern (prob (p r.f) b) (fun y => r.mid t b v x y * C y)

def pathPart (t : Tab) (p : Bias) (b : Bool) (C : Bool → ℝ) :=
  avg p (fun v => avg p (fun u => (along (prob (p r.e) b) (prob (p r.f) b)
    (responseAt t r.i r.e b u) (r.rowJ t b v) C)^2))

include ht in
lemma path_form (C : Bool → ℝ) :
    r.pathPart t p b C = avg p (fun v =>
      (sig p ht r.i r.e b).form (r.midline t p b C v)) := by
  unfold pathPart
  congr 1
  funext v
  rw [← avg_left_row]
  congr 1
  funext u
  congr 1
  unfold along
  congr 1
  funext x
  unfold midline mid bern
  ring

include ht in
lemma path_op (C : Bool → ℝ) (hs : 0 < (sig p ht r.i r.e b).mean) :
    r.pathPart t p b C ≤ (sig p ht r.i r.e b).op *
      avg p (fun u => (bern (prob (p r.f) b)
        (fun y => responseAt t r.j r.f b u y*C y))^2) := by
  rw [r.path_form ht]
  refine (avg_mono p (fun v => (sig p ht r.i r.e b).quadratic hs
    (r.midline t p b C v))).trans_eq ?_
  rw [avg_left]
  congr 1
  exact r.mid_avg ht p b (fun Y => (bern (prob (p r.f) b) (fun y => Y y*C y))^2)

include ht in
lemma skip_bound (hs : 0 < (sig p ht r.i r.e b).mean) :
    r.pathPart t p b (constLine 1) ≤
      (sig p ht r.i r.e b).skip (sig p ht r.j r.f b) := by
  have hh := r.path_op ht p b (constLine 1) hs
  simp only [constLine,mul_one] at hh
  rw [avg_right_row p ht] at hh
  exact hh

include ht in
lemma copy_bound (hs : 0 < (sig p ht r.i r.e b).mean) :
    r.pathPart t p b flag ≤ (sig p ht r.i r.e b).yes (sig p ht r.j r.f b) := by
  let q := prob (p r.f) b
  let S := sig p ht r.i r.e b
  let J := sig p ht r.j r.f b
  have hq : 0 ≤ q := (prob_range _ _).1
  change r.pathPart t p b flag ≤ q^2 * min S.U (S.op*(1-J.c))
  rw [mul_min_of_nonneg _ _ (sq_nonneg _)]
  apply le_min
  · rw [r.path_form ht]
    apply le_trans _ (avg_const p (q^2*S.U)).le
    apply avg_mono
    intro v
    apply S.flat hq
    intro x
    have he : r.midline t p b flag v x = q*r.mid t b v x true := by
      simp [midline,bern,flag,q]
    rw [he]
    exact ⟨mul_nonneg hq (flag_range _).1,mul_le_of_le_one_right hq (flag_range _).2⟩
  · refine (r.path_op ht p b flag hs).trans_eq ?_
    have he (u : Roll) : (bern (prob (p r.f) b) (fun y => responseAt t r.j r.f b u y*flag y))^2 =
        q^2*(responseAt t r.j r.f b u true)^2 := by
      simp [bern,flag,q,mul_pow]
    simp_rw [he]
    rw [avg_left,avg_response_true p ht]
    change S.op * (q^2*(1-J.c)) = _
    ring

end Triangle
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
