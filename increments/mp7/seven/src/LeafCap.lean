import LeafOptimal
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p u : Bias} {t : Tab} {r : Triangle} {a : Axis} {b : Bool} {g : Kernel} {w : ℝ}

namespace Form
def work (t : Tab) (g : Kernel) (r : Triangle) (c : Bool) :=
  fun x => g x * raw t c r.teamᶜ x
def coef (t : Tab) (g : Kernel) (p : Bias) (r : Triangle) (a : Axis) (b c : Bool) :=
  avg (pin p a b) (work t g r c)
def outside0 (t : Tab) (p : Bias) (r : Triangle) (a : Axis) (b : Bool) :=
  avg (pin p a (!b)) (raw t (!b) r.teamᶜ)
def outsideDiff (t : Tab) (p : Bias) (r : Triangle) (a : Axis) (b : Bool) :=
  outside0 t p r a b - avg (pin p a b) (raw t (!b) r.teamᶜ)

lemma mean_work (h : Form r b t g) (ha : ∀ z, z a≠b → g z=0)
    (n : Near p u r a) (c : Bool) :
    avg u (work t g r c)=prob (u a) b * coef t g p r a b c := by
  have hi : Independent r (work t g r c) := h.g_independent.mul (Independent.outside _ _ _)
  have hv : avg (pin p a (!b)) (work t g r c) = 0 := by
    unfold avg
    apply Finset.sum_eq_zero
    intro z _
    rcases (mass_good (pin p a (!b)) z).eq_or_lt with hz|hz
    · rw [←hz,zero_mul]
    have hx : z a≠b := by rw [support_pin_eq hz];cases b <;> decide
    rw [work,ha z hx,zero_mul,mul_zero]
  rw [n.average hi b,hv,mul_zero,zero_add]
  rfl

lemma columns (h : Form r b t g) (ha : ∀ z, z a≠b → g z=0) (n : Near p u r a) :
    winMass t b u = Wing.plus (coef t g p r a b b)
      (prob (u r.d) b) (prob (u r.f) b) (prob (u r.e) b) (prob (u a) b) ∧
    winMass t (!b) u =
      Wing.minus (outside0 t p r a b) (outsideDiff t p r a b) (coef t g p r a b (!b))
      (prob (u r.d) b) (prob (u r.f) b) (prob (u r.e) b) (prob (u a) b) := by
  let x := prob (u r.d) b
  let y := prob (u r.f) b
  let z := prob (u r.e) b
  let q := prob (u a) b
  have hf : avg u (raw t (!b) r.teamᶜ)=outside0 t p r a b-q*outsideDiff t p r a b := by
    rw [n.average (Independent.outside _ _ _) b]
    unfold outsideDiff outside0 q
    ring
  constructor
  · rw [block_out _ _ _ r.team]
    have he (v : Roll) : block t u b r.team v * raw t b r.teamᶜ v =
        (x*z*y)*work t g r b v := by
      rw [h.bright]
      unfold work x z y
      ring
    rw [funext he,avg_left,h.mean_work ha n b]
    unfold Wing.plus x z y
    ring
  · rw [block_out _ _ _ r.team]
    have he (v : Roll) :
        block t u (!b) r.team v * raw t (!b) r.teamᶜ v =
          Wing.dark x z y * raw t (!b) r.teamᶜ v - (x*y*(1-z))*work t g r (!b) v := by
      rw [h.shade]
      unfold work x z y
      ring
    rw [funext he,avg_sub,avg_left,avg_left,h.mean_work ha n (!b),hf]
    unfold Wing.minus Wing.dark x z y q
    ring

theorem bound (h : Form r b t g) (hw : Wing p r a) (ha : ∀ z, z a≠b → g z=0)
    (hl : Least p t (value 7) w)
    (hf : ∀ d, d=r.d ∨ d=r.e ∨ d=r.f ∨ d=a → Forces t p d b) :
    prob (p r.d) b * prob (p r.f) b ≤ 4/9 := by
  let W := value 7/(1-side w b)
  have he0 : 0 < W := div_pos (lt_trans (by norm_num [Vlo]) lower_numeric)
    (by rw [←side_inv];exact side_pos hl.weight _)
  have hz (d : Axis) (hd : d ∈ live p) (hs : d=r.d ∨ d=r.e ∨ d=r.f ∨ d=a) :
      Wing.minus (outside0 t p r a b) (outsideDiff t p r a b) (coef t g p r a b (!b))
        (prob (pin p d (!b) r.d) b) (prob (pin p d (!b) r.f) b)
        (prob (pin p d (!b) r.e) b) (prob (pin p d (!b) a) b)=W :=
    (h.columns ha (Wing.pin_near hs _ _)).2.symm.trans (force_pinned hl hd (hf d hs))
  have hu (d : Axis) : prob (pin p d (!b) d) b=0 := by cases b <;> simp [pin,prob]
  have he {d e : Axis} (hd : e≠d) : prob (pin p d (!b) e) b = prob (p e) b := by
    simp [pin,hd]
  obtain ⟨hde,hef,hfd⟩ := r.distinct
  obtain ⟨had,hae,haf⟩ := hw.indep
  apply Wing.scalar_cap (A:=outside0 t p r a b) (B:=outsideDiff t p r a b)
    (C:=coef t g p r a b (!b)) (K:=coef t g p r a b b)
    (prob_live hw.ld b) (prob_live hw.lf b) (prob_live hw.le b) (prob_live hw.la b) he0
  · simpa only [hu,he hfd,he hde.symm,he had] using hz _ hw.ld (.inl rfl)
  · simpa only [hu,he hfd.symm,he hef,he haf] using hz _ hw.lf (.inr (.inr (.inl rfl)))
  · simpa only [hu,he hde,he hef.symm,he hae] using hz _ hw.le (.inr (.inl rfl))
  · simpa only [hu,he had.symm,he haf.symm,he hae.symm] using hz _ hw.la (.inr (.inr (.inr rfl)))
  · intro s hs y hy z hz q hq hh
    obtain ⟨u,n,he,hs',hy',hz',hq'⟩ := hw.realize b hs hy hz hq
    obtain ⟨h1,h2⟩ := h.columns ha n
    rw [hs',hy',hz',hq',hh] at h1
    rw [hs',hy',hz',hq'] at h2
    obtain ⟨h3,h4⟩ := h.columns ha (p:=p) (u:=p) (fun _ _ _ _ _ => rfl)
    rw [←h3] at h1
    have hv : winMass t b p=value 7 := by cases b;exact hl.balancedT;exact hl.balancedH
    have hv' : winMass t (!b) p=value 7 := by cases b;exact hl.balancedH;exact hl.balancedT
    rw [←h2,←h4,hv']
    exact no_strict hl he (h1.trans hv)
end Form

lemma Wing.force_spokes (hw : Wing p r a) (ht : Least p t (value 7) w)
    (hs : r.TightTwo t p b) (ha : Forces t p a b) :
    prob (p r.d) b * prob (p r.f) b ≤ 4/9 := by
  let L : Batch := {a}
  have hL : L ⊆ extAt r.team r.k := Finset.singleton_subset_iff.mpr hw.ext
  have hh := hw.kept ht.admissible hs hL (fun d hd => (Finset.mem_singleton.mp hd).symm ▸ ha)
  have hu := arrange_adm r ht.admissible p b L
  obtain ⟨v,hv⟩ := ht.retain hu hh
  have hg (z : Roll) (hz : z a≠b) : gForm r t b L z=0 := by simp [gForm,stamp,L,lamp,hz]
  apply (hw.form ht.admissible b hL).bound hw hg hv
  intro d hd z hz
  have h0 := no_extra ht hu hh hz
  rcases hd with hd|hd|hd|hd
  · rw [hd];exact (hs.1 z h0).1
  · rw [hd];exact (hs.1 z h0).2.1
  · rw [hd];exact (hs.1 z h0).2.2
  · rw [hd];exact ha _ h0

theorem Wing.exact_bound (hw : Wing p r a) (ht : Least p t (value 7) w)
    (hs : r.TightTwo t p b) (ha : Forces t p a b)
    {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x) :
    value 7 ≤ headScore 2 x (pairBias x) := by
  have hh := hs.bound ht.admissible (hw.force_spokes ht hs ha) hx he
  rwa [ht.balancedH,ht.balancedT,min_self] at hh

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
