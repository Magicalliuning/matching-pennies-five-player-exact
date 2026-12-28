import Jet

/-! Quadratic obstruction on the tangent space of the two payoffs.
Here "second" is a Taylor coefficient, without the factorial. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
open Filter Topology
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ} {d : Axis}

def slope (p : Bias) (f : Roll → ℝ) (d : Axis) :=
  (p d : ℝ) * (avg (pin p d true) f - avg p f)

lemma pin_signal (p : Bias) (d : Axis) (b : Bool) (f : Roll → ℝ) :
    avg (pin p d b) (fun z => f z * signal p d z) =
    avg (pin p d b) f * ((if b then 1 else 0) - (p d:ℝ)) := by
  unfold avg
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  rcases (mass_good (pin p d b) z).eq_or_lt with hz|hz
  · rw [← hz,zero_mul,zero_mul,zero_mul]
  · dsimp only [signal]
    rw [support_pin_eq hz,mul_assoc]

lemma avg_signal (p : Bias) (d : Axis) (f : Roll → ℝ) :
    avg p (fun z => f z * signal p d z) = slope p f d := by
  unfold slope
  rw [avg_split p d, pin_signal, pin_signal, avg_split p d f]
  simp only [Bool.false_eq_true,↓reduceIte]
  ring

lemma first_sum (p : Bias) (f : Roll → ℝ) (a : Dir) :
    first p f a = ∑ d, a d * slope p f d := by
  unfold first test
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← avg_signal]
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

def impulse (d : Axis) (c : ℝ) : Dir := fun e => if d=e then c else 0

lemma first_impulse (p : Bias) (f : Roll → ℝ) (d : Axis) (c : ℝ) :
    first p f (impulse d c) = c * slope p f d := by
  rw [first_sum]
  simp [impulse,ite_mul]

lemma Least.slope_zero (h : Least p t (value 7) w) (d : Axis) :
    linear (slope p (plus t) d) (slope p (minus t) d) w = 0 := by
  have hh : avg p (plus t) = value 7 := h.balancedH
  have ht : avg p (minus t) = value 7 := h.balancedT
  unfold slope
  rw [hh,ht]
  by_cases hd : d ∈ live p
  · have hx : linear (avg (pin p d true) (plus t)) (avg (pin p d true) (minus t)) w =
        value 7 := h.axis d hd true
    unfold linear at *
    linarith only [congrArg (fun y : ℝ => (p d:ℝ)*y) hx]
  · obtain ⟨b,hb⟩ := not_live_pin hd
    cases b
    · have hd0 : (p d:ℝ) = 0 := by
        have hx := congrFun hb d
        simpa [pin] using (congrArg Subtype.val hx).symm
      simp [hd0,linear]
    · rw [hb,hh,ht]
      simp [linear]

lemma Least.tangent (h : Least p t (value 7) w) (a : Dir)
    (ha : first p (plus t) a = 0) : first p (minus t) a = 0 := by
  have he : linear (first p (plus t) a) (first p (minus t) a) w = 0 := by
    rw [first_sum,first_sum]
    unfold linear
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun d _ => ?_
    have hu := h.slope_zero d
    unfold linear at hu
    linarith only [congrArg (fun x : ℝ => a d*x) hu]
  unfold linear at he
  rw [ha,mul_zero,zero_add] at he
  exact (mul_eq_zero.mp he).resolve_left (sub_pos.mpr h.weight.2).ne'

lemma Least.has_axis (h : Least p t (value 7) w) : (live p).Nonempty := by
  by_contra hn
  obtain ⟨z,hz⟩ := pure_law (Finset.not_nonempty_iff_eq_empty.mp hn)
  have hh : avg p (plus t) = value 7 := h.balancedH
  have ht : avg p (minus t) = value 7 := h.balancedT
  rw [hz] at hh ht
  have hv : 0 < value 7 := (show 0 < Vlo by norm_num [Vlo]).trans lower_numeric
  rcases h.admissible.2 0 (fun d => z d.1) with h0|h0
  · exact (hv.trans_eq hh.symm).ne' (Finset.prod_eq_zero (Finset.mem_univ 0) (by rw [h0]; simp))
  · exact (hv.trans_eq ht.symm).ne' (Finset.prod_eq_zero (Finset.mem_univ 0) (by rw [h0]; simp))

lemma Least.slope_pos (h : Least p t (value 7) w) (hd : d ∈ live p) :
    0 < slope p (plus t) d := by
  apply mul_pos (mem_live.mp hd).1
  exact sub_pos.mpr (h.balancedH.trans_lt (h.sides hd).2)

lemma common_accel {x y H T w : ℝ} (hx : 0 < x) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (he : linear x y w = 0) (hp : 0 < linear H T w) :
    ∃ c : ℝ, 0 < c*x+H ∧ 0 < c*y+T := by
  let c := (linear H T w-H)/x
  have hc : c*x+H = linear H T w := by unfold c; rw [div_mul_cancel₀ _ hx.ne']; ring
  have ht : c*y+T = linear H T w := by
    apply mul_left_cancel₀ (sub_pos.mpr hw.2).ne'
    unfold linear at he hc ⊢
    linarith only [congrArg (fun z : ℝ => c*z) he, congrArg (fun z : ℝ => w*z) hc]
  exact ⟨c,hp.trans_eq hc.symm,hp.trans_eq ht.symm⟩

theorem Least.curvature (h : Least p t (value 7) w) (a : Dir)
    (ha : first p (plus t) a = 0) :
    linear (second p (plus t) a) (second p (minus t) a) w ≤ 0 := by
  by_contra! hn
  obtain ⟨d,hd⟩ := h.has_axis
  obtain ⟨c,hc,ht⟩ := common_accel (h.slope_pos hd) h.weight (h.slope_zero d) hn
  have hx := path_expands p (plus t) a (impulse d c)
  have hy := path_expands p (minus t) a (impulse d c)
  have h1 : avg p (plus t) = value 7 := h.balancedH
  have h2 : avg p (minus t) = value 7 := h.balancedT
  rw [h1,ha,first_impulse] at hx
  rw [h2,h.tangent a ha,first_impulse] at hy
  have hs := (speed_ok p a (impulse d c)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  obtain ⟨s,hs,hH,hT⟩ := (hs.and ((hx.rises hc).and (hy.rises ht))).exists
  obtain ⟨q,hq⟩ := path_attain hs
  rw [hq] at hH hT
  have hub : min (avg q (plus t)) (avg q (minus t)) ≤ value 7 :=
    (value_attained 7).2 ⟨(q,t),rfl⟩
  exact not_lt.mpr hub (lt_min hH hT)

def Curvature (p : Bias) (t : Tab) (w : ℝ) : Prop :=
  ∀ a : Dir, first p (plus t) a = 0 →
    linear (second p (plus t) a) (second p (minus t) a) w ≤ 0

theorem seven_curvature_iff {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (h : rootEq r) :
    IsGreatest (groupPairsValues 2) (value 7) ↔
      ∀ (p : Bias) (t : Tab) (v w : ℝ), PairTest p t v w → Pivots p t →
        6191442904430897288 / (10:ℝ)^19 < 128*v^2 → Curvature p t w →
        v ≤ r^3 * (2*r^2/(1+r))^2 := by
  constructor
  · exact fun hall p t v w hc hp hv _ => (seven_pivot_iff hr h).mp hall p t v w hc hp hv
  · intro hall
    obtain ⟨q,u,w,hq⟩ := least_exists
    apply (seven_iff hr h).mpr
    intro f hf
    exact (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩).trans
      (hall q u _ w hq.pair_test hq.pivots necessary_product hq.curvature)
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
