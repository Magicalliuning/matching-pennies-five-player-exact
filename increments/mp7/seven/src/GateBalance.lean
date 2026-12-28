import GateSlices
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {b c : Bool} {w : ℝ} {i : Player} {X Y : Kernel}

def gauge (p : Bias) (r : Triangle) (b : Bool) (f : Bool → ℝ) :=
  linear (f b) (f (!b)) (prob (p r.e) b)

lemma gauge_mean (p : Bias) (r : Triangle) (b : Bool) (f : Kernel) :
    avg p f=gauge p r b (fun c => avg (pin p r.e c) f) := by
  rw [avg_split p r.e]
  cases b <;> simp [gauge,linear,prob,add_comm]

lemma gauge_average (p : Bias) (r : Triangle) (b : Bool) (f : Bool → ℝ)
    {s : ℝ} (he : ∀ c, f c=s) : gauge p r b f=s := by
  unfold gauge linear
  rw [he,he];ring

lemma gauge_lower {f g : Bool → ℝ} (h : ∀ c, f c≤g c) (p : Bias) (r : Triangle) (b : Bool) :
    gauge p r b f ≤ gauge p r b g :=
  add_le_add (mul_le_mul_of_nonneg_left (h _) (prob_nonneg _ _))
    (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr (prob_range _ _).2))

def jointPay (r : Triangle) (t : Tab) (p : Bias) (b : Bool) (c : Bool) :=
  crossPay t p b r.teamᶜ (pair (L r t b c) (R r t b c))

lemma gauge_merge (r : Triangle) (ht : Admissible t) (b : Bool) (p : Bias) :
    let A := gauge p r b (a r t p b)
    let B := back t p b r.teamᶜ
    let C := gauge p r b (jointPay r t p b)
    A*(B-C) ≤ value 7*(A+(B-C)) := by
  have hh (d : Bool) : Soft.pay t p d r.teamᶜ (combine r t b) =
      gauge p r b (fun c => Solo.head t p d r.teamᶜ (L r t b c) (R r t b c)) := by
    unfold Soft.pay
    rw [gauge_mean p r b]
    apply congrArg (gauge p r b)
    funext c
    exact selected r ht p b c d
  have h0 := select_merge r t b p
  dsimp only [crossPay] at h0
  rw [hh,hh] at h0
  exact h0

lemma Live.replace (h : Live p t r b) (ht : Least p t (value 7) w) :
    ∃ z, Least p (decorate r t b) (value 7) z ∧ Live p (decorate r t b) r b := by
  have hk := h.keep ht
  have hu := decorate_ok r ht.admissible b
  obtain ⟨v,hv⟩ := ht.retain hu hk
  refine ⟨v,hv,h.tip,h.ld,h.lf,⟨h.flex.1,?_⟩,
    fun z hz => h.fd z (no_extra ht hu hk hz),fun z hz => h.ff z (no_extra ht hu hk hz)⟩
  intro c hc
  exact h.flex.2 c (fun z hz => hc z ⟨hz.1,by rw [hk c z hz];exact zero_lt_one⟩)

def averageT (r : Triangle) (t : Tab) (p : Bias) (b : Bool) :=
  gauge p r b (a r t p b)

structure Entries (r : Triangle) (t : Tab) (p : Bias) (b : Bool) (x y d : ℝ) : Prop where
  adm : Admissible t
  xv : x ∈ Set.Ioo (0:ℝ) 1
  yv : y ∈ Set.Ioo (0:ℝ) 1
  zv : r.e∈live p
  dv : d∈Set.Ioo (0:ℝ) 1
  hA : value 7=x*y*averageT r t p b
  hB : value 7=span x y*back t p b r.teamᶜ -
    x*(1-y)*gauge p r b (u r t p b) - y*(1-x)*gauge p r b (v r t p b)
  first : (1-d)*(back t p b r.teamᶜ-x*gauge p r b (u r t p b))=value 7
  second : (1-d)*(back t p b r.teamᶜ-y*gauge p r b (v r t p b))=value 7
  drop : (1-d)*(span x y*back t p b r.teamᶜ) ≤ value 7
  axis : ∀ c, d*(x*y*a r t p b c)+(1-d)*(span x y*back t p b r.teamᶜ -
    x*(1-y)*u r t p b c - y*(1-x)*v r t p b c)=value 7

lemma split_column (r : Triangle) (p : Bias) (t : Tab) (b c : Bool) :
    winMass t c p = gauge p r b (fun a => winMass t c (pin p r.e a)) :=
  gauge_mean p r b _

theorem entries (ht : Admissible t)
    (h : Live p (decorate r t b) r b) (hv : Least p (decorate r t b) (value 7) w) :
    Entries r t p b (prob (p r.d) b) (prob (p r.f) b) (side w b) := by
  have h1 : value 7=winMass (decorate r t b) b p := by
    cases b;exact hv.balancedT.symm;exact hv.balancedH.symm
  have h2 : value 7=winMass (decorate r t b) (!b) p := by
    cases b;exact hv.balancedH.symm;exact hv.balancedT.symm
  have hd := side_pos hv.weight (!b)
  rw [side_inv] at hd
  refine ⟨ht,prob_live h.ld _,prob_live h.lf _,h.flex.1,⟨side_pos hv.weight _,by linarith⟩,
    ?_,?_,?_,?_,?_,?_⟩
  · rw [h1,split_column r p _ b]
    unfold averageT gauge linear
    simp only [child_pos r ht]
    ring
  · rw [h2,split_column r p _ b]
    unfold gauge linear span
    simp only [child_neg r ht]
    ring
  · have hh := h.ff.cost h.lf hv
    rw [gauge_mean p r b] at hh
    unfold gauge linear at hh ⊢
    simp only [omit_right r ht] at hh
    linarith only [hh]
  · have hh := h.fd.cost h.ld hv
    rw [gauge_mean p r b] at hh
    unfold gauge linear at hh ⊢
    simp only [omit_left r ht] at hh
    linarith only [hh]
  · have hh := hv.side_bound r.e (!b)
    rw [side_inv,omit_pair r ht] at hh
    exact hh
  intro c
  have hh := hv.axis _ h.flex.1 c
  have he : side w b * winMass (decorate r t b) b (pin p r.e c)+
      (1-side w b)*winMass (decorate r t b) (!b) (pin p r.e c)=value 7 := by
    change linear (winMass (decorate r t b) true _) (winMass (decorate r t b) false _) _ = _ at hh
    cases b
    · simp only [side,Bool.false_eq_true,↓reduceIte,sub_sub_cancel,Bool.not_false]
      rw [add_comm]
      exact hh
    exact hh
  rw [child_pos r ht,child_neg r ht] at he
  exact he

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
