import LowTwo
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {w d x y h s : ℝ} {b c : Bool}
  {F G : Kernel} {S : Team}

lemma gauge_cap {f : Bool → ℝ} (p : Bias) (r : Triangle) (b : Bool)
    (he : f (!b)≤f b) : f (!b) ≤ gauge p r b f ∧ gauge p r b f ≤ f b := by
  unfold gauge linear
  constructor
  · linarith only [mul_le_mul_of_nonneg_left he (prob_nonneg (p r.e) b)]
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (prob_range (p r.e) b).2)]

lemma gauge_scale (p : Bias) (r : Triangle) (b : Bool) (f g : Bool → ℝ) {m : ℝ}
    (hh : ∀ c, f c ≤ m*g c) : gauge p r b f ≤ m*gauge p r b g := by
  apply le_trans (gauge_lower hh p r b)
  unfold gauge linear
  exact le_of_eq (by ring)

lemma gate_le (r : Triangle) (ht : Admissible t) (b : Bool) (i : Player) (z : Roll) :
    leaf r t b (!b) i z ≤ leaf r t b b i z := by
  apply Towards.on_row _ ht
  intro d hd
  by_cases h : d ∈ internal r.team
  · by_cases hh : d=r.e
    · simp only [patch,if_pos h,Solo.fix,if_pos hh]
    simp only [patch,if_pos h,Solo.fix,if_neg hh] at hd ⊢
  simpa only [patch,if_neg h] using hd

lemma LR (r : Triangle) (ht : Admissible t) (b c : Bool) (z : Roll) :
    L r t b c z ≤ L r t b b z ∧ R r t b c z ≤ R r t b b z := by
  by_cases e : c=b
  · rw [e];exact ⟨le_rfl,le_rfl⟩
  have e' : c=(!b) := by cases c <;> cases b <;> simp at e ⊢
  rw [e']
  exact ⟨gate_le _ ht _ _ _,gate_le _ ht _ _ _⟩

lemma cross (r : Triangle) (ht : Admissible t) (p : Bias) (b : Bool) :
    gauge p r b (jointPay r t p b) ≤ avg p (L r t b b)*gauge p r b (v r t p b) ∧
    gauge p r b (jointPay r t p b) ≤ avg p (R r t b b)*gauge p r b (u r t p b) := by
  have hh (c : Bool) := mode r ht b c
  have he (c : Bool) :
      jointPay r t p b c ≤ avg p (L r t b c) * v r t p b c ∧
      jointPay r t p b c ≤ avg p (R r t b c) * u r t p b c := by
    have hc := hh c
    constructor
    · exact conditional hc.gx (fun z => (hc.gy.range z).1)
        (raw_falls ht _ _) hc.left hc.right hc.disjoint p
    rw [jointPay,show pair (L r t b c) (R r t b c) = pair (R r t b c) (L r t b c) by
      funext z;exact mul_comm _ _]
    exact conditional hc.gy (fun z => (hc.gx.range z).1)
      (raw_falls ht _ _) hc.right hc.left hc.disjoint.symm p
  constructor
  · apply gauge_scale
    intro c
    exact (he c).1.trans (mul_le_mul_of_nonneg_right
      (avg_mono p (fun z => (LR r ht b c z).1))
      (avg_nonneg (fun z => mul_nonneg ((hh c).gy.range z).1 (raw_nn _ _ _ z)) p))
  apply gauge_scale
  intro c
  exact (he c).2.trans (mul_le_mul_of_nonneg_right
    (avg_mono p (fun z => (LR r ht b c z).2))
    (avg_nonneg (fun z => mul_nonneg ((hh c).gx.range z).1 (raw_nn _ _ _ z)) p))

lemma Live.strict (hr : Live p t r b) (ht : Least p t (value 7) w) :
    prob (p r.d) b * prob (p r.f) b < side w b := by
  have hh : ports p r.k={r.d,r.f} := by
    ext e
    rw [ports,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨ha,hi⟩
      have he := hr.tip.sides ha hi
      rw [spoke_symm r.jk] at he
      exact he
    · rintro (rfl|rfl)
      · exact ⟨hr.ld,by rw [r.edges.1];simp⟩
      · exact ⟨hr.lf,by rw [r.edges.2.2];simp⟩
  have hs : Plain p t r.k b := by
    intro a ha
    rw [hh,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact hr.fd
    exact hr.ff
  have he := weight_strict ht hs (by rw [hh];simp [r.distinct.2.2.symm])
  rw [Wire.weight,hh,probSet,Finset.prod_insert (by simp [r.distinct.2.2.symm]),
    Finset.prod_singleton] at he
  exact he



lemma Entries.bpos (hh : Entries r t p b x y d) : 0 < back t p b r.teamᶜ := by
  have hU : 0≤u r t p b (!b) :=
    avg_nonneg (fun z => mul_nonneg ((mode r hh.adm b (!b)).gx.range z).1 (raw_nn _ _ _ z)) _
  have hU' : 0≤u r t p b b :=
    avg_nonneg (fun z => mul_nonneg ((mode r hh.adm b b).gx.range z).1 (raw_nn _ _ _ z)) _
  have hm : 0 ≤ gauge p r b (u r t p b) := add_nonneg
    (mul_nonneg (prob_nonneg _ _) hU')
    (mul_nonneg (sub_nonneg.mpr (prob_range _ _).2) hU)
  have hv : 0 < value 7 := lt_trans (by norm_num [Vlo]) lower_numeric
  exact lt_of_le_of_lt (mul_nonneg hh.xv.1.le hm) (sub_pos.mp
    (pos_of_mul_pos_right (hv.trans_eq hh.first.symm) (sub_nonneg.mpr hh.dv.2.le)))

def Booking (r : Triangle) (t : Tab) (p : Bias) (b : Bool) (x y s : ℝ) :=
  Accounts x y (averageT r t p b) (back t p b r.teamᶜ)
    (gauge p r b (jointPay r t p b)) (gauge p r b (u r t p b)) (gauge p r b (v r t p b))
    (avg p (L r t b b)) (avg p (R r t b b)) (x*y*s)

lemma Entries.booking (hh : Entries r t p b x y d) (hw : x*y<d) :
    ∃ s, Booking r t p b x y s := by
  have h1 := cross r hh.adm p b
  have hU (c : Bool) : 0≤u r t p b c :=
    avg_nonneg (fun z => mul_nonneg ((mode r hh.adm b c).gx.range z).1 (raw_nn _ _ _ z)) _
  have hm : 0 ≤ gauge p r b (u r t p b) := add_nonneg
    (mul_nonneg (prob_nonneg _ _) (hU _))
    (mul_nonneg (sub_nonneg.mpr (prob_range _ _).2) (hU _))
  obtain ⟨a,ha⟩ := book hh.xv hh.yv hh.bpos hm (sub_pos.mpr hh.dv.2) hw hh.second hh.first
    hh.drop hh.hA hh.hB (gauge_merge r hh.adm b p) h1.1 h1.2
  refine ⟨a/(x*y),?_⟩
  unfold Booking
  rw [mul_div_cancel₀ _ (mul_pos hh.xv.1 hh.yv.1).ne']
  exact ha


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
