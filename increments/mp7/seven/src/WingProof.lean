import WingScalar

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p u : Bias} {t : Tab} {w : ℝ} {a : Axis} {b : Bool} {r : Triangle}

lemma no_strict (ht : Least p t (value 7) w) (he : live u=live p)
    (h1 : winMass t b u=value 7) : winMass t (!b) u ≤ value 7 := by
  by_contra! hh
  have hv : value 7 ≤ min (avg u (Seven.plus t)) (avg u (Seven.minus t)) := by
    cases b
    · exact le_min hh.le h1.ge
    · exact le_min h1.ge hh.le
  have hmin (d) (hd : d ∈ live u) (s : Bool) :
      min (avg (pin u d s) (Seven.plus t)) (avg (pin u d s) (Seven.minus t)) < value 7 :=
    ht.minimal _ (by rw [←he];exact pin_live hd s) _ ht.admissible
  obtain ⟨hu,hv,_⟩ := active_weight u (Seven.plus t) (Seven.minus t) (value 7)
    (fun q => (value_attained 7).2 ⟨(q,t),rfl⟩) hv (by rw [he];exact ht.has_axis) hmin
  cases b
  · exact hh.not_ge hu.le
  · exact hh.not_ge hv.le

lemma force_pinned (ht : Least p t (value 7) w) (ha : a ∈ live p) (hf : Forces t p a b) :
    winMass t (!b) (pin p a (!b))=value 7/(1-side w b) := by
  have h0 : 0 < 1-side w b := by rw [←side_inv];exact side_pos ht.weight _
  have he := hf.off ha
  have hh := ht.axis a ha (!b)
  change linear (winMass t true (pin p a (!b))) (winMass t false (pin p a (!b))) w = _ at hh
  rw [eq_div_iff h0.ne']
  unfold linear at hh
  cases b
  · change winMass t true (pin p a (!false)) * (1-(1-w))=_
    simp only [Bool.not_false] at he hh ⊢
    rw [he] at hh
    linarith only [hh]
  · change winMass t false (pin p a (!true)) * (1-w)=_
    simp only [Bool.not_true] at he hh ⊢
    rw [he] at hh
    linarith only [hh]

lemma vary_bias (b : Bool) {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    ∃ q : I, prob q b=s ∧ (q:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by
  cases b
  · exact ⟨⟨1-s,sub_nonneg.mpr hs.2.le,sub_le_self _ hs.1.le⟩,by simp [prob],
      sub_pos.mpr hs.2,sub_lt_self _ hs.1⟩
  · exact ⟨⟨s,hs.1.le,hs.2.le⟩,rfl,hs⟩

lemma keep_live {q : I} (ha : a ∈ live p) (hq : (q:ℝ) ∈ Set.Ioo (0:ℝ) 1) :
    live (Function.update p a q)=live p := by
  ext d
  by_cases he : d=a
  · subst d
    exact iff_of_true (mem_live.mpr (by rw [Function.update_self];exact hq)) ha
  · simp only [mem_live,Function.update_of_ne he]

namespace Wing
variable (h : Wing p r a)

include h in
lemma realize (b : Bool) {s t z q : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (hz : z ∈ Set.Ioo (0:ℝ) 1) (hq : q ∈ Set.Ioo (0:ℝ) 1) :
    ∃ u, Near p u r a ∧ live u=live p ∧ prob (u r.d) b=s ∧ prob (u r.f) b=t ∧
    prob (u r.e) b=z ∧ prob (u a) b=q := by
  obtain ⟨S,hS,hS'⟩ := vary_bias b hs
  obtain ⟨T,hT,hT'⟩ := vary_bias b ht
  obtain ⟨Z,hZ,hZ'⟩ := vary_bias b hz
  obtain ⟨Q,hQ,hQ'⟩ := vary_bias b hq
  let v := Function.update p a Q
  let u := Function.update v r.f T
  let x := Function.update u r.e Z
  let y := Function.update x r.d S
  have hv : live v=live p := keep_live h.la hQ'
  have hu : live u=live p :=
    (keep_live (p:=v) (a:=r.f) (by rw [hv];exact h.lf) hT').trans hv
  have hx : live x=live p :=
    (keep_live (p:=u) (a:=r.e) (by rw [hu];exact h.le) hZ').trans hu
  have hy : live y=live p :=
    (keep_live (p:=x) (a:=r.d) (by rw [hx];exact h.ld) hS').trans hx
  refine ⟨y,?_,hy,?_,?_,?_,?_⟩
  · intro d hd he hf ha
    simp [y,x,u,v,hd,he,hf,ha]
  · simpa [y] using hS
  · simpa [y,x,u,r.distinct.2.2,r.distinct.2.1.symm] using hT
  · simpa [y,x,r.distinct.1.symm] using hZ
  · simpa [y,x,u,v,h.indep.1,h.indep.2.1,h.indep.2.2] using hQ

lemma pin_near {d : Axis} (hd : d=r.d ∨ d=r.e ∨ d=r.f ∨ d=a) (b : Bool) (p : Bias) :
    Near p (pin p d b) r a := by
  intro e he1 he2 he3 he4
  have hne : e≠d := by rcases hd with rfl|rfl|rfl|rfl <;> assumption
  simp [pin,hne]

include h in
lemma scalar (hl : Least p (coded p b) (value 7) w) :
    prob (p r.d) b * prob (p r.f) b ≤ 4/9 := by
  let W := value 7/(1-side w b)
  have hw : 0 < W := div_pos (lt_trans (by norm_num [Vlo]) lower_numeric)
    (by rw [←side_inv];exact side_pos hl.weight _)
  have hz (d : Axis) (hd : d ∈ live p) (hs : d=r.d ∨ d=r.e ∨ d=r.f ∨ d=a) :
      minus (A p r a b) (B p r a b) (coef p r a b (!b))
        (prob (pin p d (!b) r.d) b) (prob (pin p d (!b) r.f) b)
        (prob (pin p d (!b) r.e) b) (prob (pin p d (!b) a) b)=W :=
    (h.columns (pin_near hs _ _) b).2.symm.trans
      (force_pinned hl hd (coded_forced _ _ hd))
  have hu (d : Axis) : prob (pin p d (!b) d) b=0 := by cases b <;> simp [pin,prob]
  have he {d e : Axis} (hd : e≠d) : prob (pin p d (!b) e) b = prob (p e) b := by
    simp [pin,hd]
  obtain ⟨hde,hef,hfd⟩ := r.distinct
  obtain ⟨had,hae,haf⟩ := h.indep
  apply scalar_cap (A:=A p r a b) (B:=B p r a b) (C:=coef p r a b (!b)) (K:=coef p r a b b)
    (prob_live h.ld b) (prob_live h.lf b) (prob_live h.le b) (prob_live h.la b) hw
  · simpa only [hu,he hfd,he hde.symm,he had] using hz _ h.ld (.inl rfl)
  · simpa only [hu,he hfd.symm,he hef,he haf] using hz _ h.lf (.inr (.inr (.inl rfl)))
  · simpa only [hu,he hde,he hef.symm,he hae] using hz _ h.le (.inr (.inl rfl))
  · simpa only [hu,he had.symm,he haf.symm,he hae.symm] using hz _ h.la (.inr (.inr (.inr rfl)))
  · intro s hs t ht z hz q hq hh
    obtain ⟨u,n,he,hs',ht',hz',hq'⟩ := h.realize b hs ht hz hq
    obtain ⟨h1,h2⟩ := h.columns n b
    rw [hs',ht',hz',hq',hh] at h1
    rw [hs',ht',hz',hq'] at h2
    obtain ⟨h3,h4⟩ := h.columns (u:=p) (fun _ _ _ _ _ => rfl) b
    rw [←h3] at h1
    have hv : winMass (coded p b) b p=value 7 := by cases b;exact hl.balancedT;exact hl.balancedH
    have hv' : winMass (coded p b) (!b) p=value 7 := by cases b;exact hl.balancedH;exact hl.balancedT
    rw [←h2,←h4,hv']
    exact no_strict hl he (h1.trans hv)

end Wing

theorem Uniform.covers (h : Uniform p t b) (ht : Least p t (value 7) w) :
    ∃ r : Triangle, r.Covers t p := by
  by_contra! hn
  obtain ⟨r,a,ha,hh⟩ := h.wing ht hn
  obtain ⟨v,hv⟩ := h.recode ht
  exact hh.not_ge (ha.scalar hv)

theorem Uniform.bound (h : Uniform p t b) (ht : Least p t (value 7) w)
    {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x) :
    value 7 ≤ headScore 2 x (pairBias x) := by
  obtain ⟨s,hs⟩ := h.covers ht
  exact hs.bound ht hx he

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
