import LeafCap
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {a : Axis} {b : Bool} {g : Kernel} {w : ℝ}

def low (s h : ℝ) := 1-h*s^2*(2-s)
def tail (s h : ℝ) := 1-3*h*s^2+h*(1+h)*s^3
def price (s h : ℝ) := (1-s)*s^2*h/low s h
def gain (s h : ℝ) := 8*h*s^3*tail s h

lemma low_pos {s h : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) (hh : h ∈ Set.Icc (0:ℝ) 1) :
    0 < low s h := by
  have he : 0 ≤ s^2*(2-s) := mul_nonneg (sq_nonneg _) (by linarith [hs.2])
  unfold low
  linarith only [mul_le_of_le_one_left he hh.2,hs.2,mul_nonneg hs.1.le (sq_nonneg (1-s))]

lemma price_nn {s h : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) (hh : h ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ price s h := div_nonneg (mul_nonneg (mul_nonneg
      (sub_nonneg.mpr hs.2.le) (sq_nonneg _)) hh.1) (low_pos hs hh).le

lemma first (hf : Form r b t g) (p : Bias) :
    winMass t b p = prob (p r.d) b*prob (p r.e) b*prob (p r.f) b*
      Soft.pay t p b r.teamᶜ g := by
  rw [block_out _ _ _ r.team]
  simp only [hf.bright, mul_assoc]
  unfold Soft.pay
  rw [←avg_left,←avg_left,←avg_left]

lemma second (hf : Form r b t g) (p : Bias) :
    winMass t (!b) p = Wing.dark (prob (p r.d) b) (prob (p r.e) b) (prob (p r.f) b)*
      avg p (raw t (!b) r.teamᶜ) - prob (p r.d) b*prob (p r.f) b*(1-prob (p r.e) b)*
      Soft.pay t p (!b) r.teamᶜ g := by
  rw [block_out _ _ _ r.team]
  simp only [hf.shade,sub_mul,avg_sub,Soft.pay,mul_assoc,avg_left]

lemma previous (hf : Form r b t g) (ht : Least p t (value 7) w)
    {d : Axis} (hd : d ∈ live p) (hi : d ∈ internal r.team) (hu : Forces t p d b) :
    Wing.dark (prob (pin p d (!b) r.d) b) (prob (pin p d (!b) r.e) b)
      (prob (pin p d (!b) r.f) b)*avg p (raw t (!b) r.teamᶜ) -
    prob (pin p d (!b) r.d) b*prob (pin p d (!b) r.f) b*
      (1-prob (pin p d (!b) r.e) b)*Soft.pay t p (!b) r.teamᶜ g =
      value 7/(1-side w b) := by
  have h1 := Independent.outside t (!b) r
  have h2 := hf.g_independent.mul h1
  have he := second hf (pin p d (!b))
  rw [force_pinned ht hd hu,Soft.pay,pin_relabel _ _ _ _ (h1 _ hi),
    pin_relabel _ _ _ _ (h2 _ hi)] at he
  exact he.symm

lemma get_form (hw : Wing p r a) (ht : Least p t (value 7) w) (hs : r.TightTwo t p b) :
    ∃ u g v, Form r b u g ∧ (∀ z, g z ∈ Set.Icc (0:ℝ) 1) ∧
      Least p u (value 7) v ∧ r.TightTwo u p b := by
  have hh : (∅:Batch) ⊆ extAt r.team r.k := Finset.empty_subset _
  have h1 := hw.kept ht.admissible hs hh (by simp)
  have h2 := arrange_adm r ht.admissible p b ∅
  obtain ⟨v,hv⟩ := ht.retain h2 h1
  refine ⟨_,_,v,hw.form ht.admissible b hh,?_,hv,
    fun z hz => hs.1 z (no_extra ht h2 h1 hz),fun z hz => hs.2 z (no_extra ht h2 h1 hz)⟩
  intro z
  simp only [gForm,stamp,Finset.prod_empty,mul_one]
  exact face_range _ _

lemma pin_eqs (hw : Wing p r a) (ht : Least p t (value 7) w) (hs : r.TightTwo t p b)
    (hf : Form r b t g) :
    let s := prob (p r.d) b
    let z := prob (p r.e) b
    let B := avg p (raw t (!b) r.teamᶜ)
    let D := Soft.pay t p (!b) r.teamᶜ g
    let W := value 7/(1-side w b)
    0 < B ∧ prob (p r.f) b=s ∧ (1-s*z)*B=W ∧ z*B=s*D := by
  have hd := previous hf ht hw.ld r.in_team.1 (fun x hx => (hs.1 x hx).1)
  have he := previous hf ht hw.le r.in_team.2.1 (fun x hx => (hs.1 x hx).2.1)
  have hh := previous hf ht hw.lf r.in_team.2.2 (fun x hx => (hs.1 x hx).2.2)
  have hu (d : Axis) : prob (pin p d (!b) d) b=0 := by cases b <;> simp [pin,prob]
  have hn {d e : Axis} (h : e≠d) : prob (pin p d (!b) e) b = prob (p e) b := by simp [pin,h]
  obtain ⟨hde,hef,hfd⟩ := r.distinct
  simp only [hu,hn hde,hn hde.symm,hn hef,hn hef.symm,hn hfd,hn hfd.symm,
    Wing.dark,zero_mul,mul_zero,sub_zero,zero_add,add_zero,one_mul,mul_one] at hd he hh
  have hp : 0 < avg p (raw t (!b) r.teamᶜ) :=
    lt_of_lt_of_le (lt_trans (by norm_num [Vlo]) lower_numeric) (by
      have hv : winMass t (!b) p=value 7 := by cases b;exact ht.balancedH;exact ht.balancedT
      rw [←hv]
      exact avg_mono p (win_le_raw t (!b) _))
  have hf' : prob (p r.f) b=prob (p r.d) b := by
    apply mul_right_cancel₀ hp.ne'
    apply mul_left_cancel₀ (prob_live hw.le b).1.ne'
    linarith only [hd,hh]
  rw [hf'] at he
  refine ⟨hp,hf',by linarith only [hh],?_⟩
  apply mul_left_cancel₀ (prob_live hw.ld b).1.ne'
  linarith only [hh,he]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
