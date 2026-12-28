import WingLaw
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire.Wing
open Filter Topology
noncomputable section

def tiltS (s u : ℝ) := s/(1+2*u)
def tiltQ (q u : ℝ) := q*(1+3*u)
def tiltZ (z u : ℝ) := z*(1+2*u)^2/(1+3*u)
def raiseTerm (P D R u : ℝ) :=
  3*(3*P-D)/(1+3*u)-4*u*R/(1+2*u)^2

lemma variation {s q z P D R : ℝ}
    (hs : s ∈ Set.Ioo (0:ℝ) 1) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (hp : 0 < 3*P-D) :
    ∃ u : ℝ, 0 < u ∧ tiltS s u ∈ Set.Ioo (0:ℝ) 1 ∧
      tiltQ q u ∈ Set.Ioo (0:ℝ) 1 ∧ tiltZ z u ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < raiseTerm P D R u := by
  have h1 : ContinuousAt (tiltS s) 0 := by unfold tiltS;fun_prop (disch := norm_num)
  have h2 : ContinuousAt (tiltQ q) 0 := by unfold tiltQ;fun_prop
  have h3 : ContinuousAt (tiltZ z) 0 := by unfold tiltZ;fun_prop (disch := norm_num)
  have h4 : ContinuousAt (raiseTerm P D R) 0 := by unfold raiseTerm;fun_prop (disch := norm_num)
  have hh : 0 < raiseTerm P D R 0 := by
    simp [raiseTerm]
    linarith only [hp]
  have h1' : ∀ᶠ u in 𝓝 (0:ℝ), tiltS s u ∈ Set.Ioo (0:ℝ) 1 :=
    h1.eventually (isOpen_Ioo.mem_nhds (by simpa [tiltS] using hs))
  have h2' : ∀ᶠ u in 𝓝 (0:ℝ), tiltQ q u ∈ Set.Ioo (0:ℝ) 1 :=
    h2.eventually (isOpen_Ioo.mem_nhds (by simpa [tiltQ] using hq))
  have h3' : ∀ᶠ u in 𝓝 (0:ℝ), tiltZ z u ∈ Set.Ioo (0:ℝ) 1 :=
    h3.eventually (isOpen_Ioo.mem_nhds (by simpa [tiltZ] using hz))
  have h4' : ∀ᶠ u in 𝓝 (0:ℝ), 0 < raiseTerm P D R u := h4.eventually (lt_mem_nhds hh)
  have he := (h1'.and (h2'.and (h3'.and h4'))).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  exact ((show ∀ᶠ u in 𝓝[>] (0:ℝ), 0<u from self_mem_nhdsWithin).and he).exists

lemma plus_equal (K s z q u : ℝ) (hu : 0 < u) :
    plus K (tiltS s u) (tiltS s u) (tiltZ z u) (tiltQ q u)=plus K s s z q := by
  unfold plus tiltS tiltQ tiltZ
  field_simp

def delta (P Q D E R u : ℝ) :=
  -3*u*P/(1+3*u)-3*u*Q+u*D/(1+3*u)+2*u*E+u*(1+4*u)*R/(1+2*u)^2

lemma delta_eq (A B C s z q u : ℝ) (hu : 0<u) :
    minus A B C (tiltS s u) (tiltS s u) (tiltZ z u) (tiltQ q u)-minus A B C s s z q =
      delta (A*s^2*z) (q*B) (2*A*s*z) (2*q*B*s*z) (q*C*s^2) u := by
  unfold minus delta tiltS tiltQ tiltZ
  field_simp
  ring

lemma delta_linear {P Q D E R u : ℝ} (hu : 0 < u)
    (h1 : Q=D-P-R) (h2 : E=D-2*R) :
    delta P Q D E R u=u^2*raiseTerm P D R u := by
  rw [h1,h2]
  unfold delta raiseTerm
  field_simp
  ring

theorem scalar_cap {A B C K s t z q W : ℝ}
    (hs : s ∈ Set.Ioo (0:ℝ) 1) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (hw : 0<W)
    (hs0 : minus A B C 0 t z q=W) (ht0 : minus A B C s 0 z q=W)
    (hz0 : minus A B C s t 0 q=W) (hq0 : minus A B C s t z 0=W)
    (hmax : ∀ s' ∈ Set.Ioo (0:ℝ) 1, ∀ t' ∈ Set.Ioo (0:ℝ) 1,
      ∀ z' ∈ Set.Ioo (0:ℝ) 1, ∀ q' ∈ Set.Ioo (0:ℝ) 1,
      plus K s' t' z' q'=plus K s t z q →
      minus A B C s' t' z' q' ≤ minus A B C s t z q) :
    s*t ≤ 4/9 := by
  have hAB : 0 < A-q*B := by
    have hh : 0 < (1-z*t)*(A-q*B) := by unfold minus at hs0;linarith only [hw,hs0]
    exact pos_of_mul_pos_right hh
      (sub_nonneg.mpr (mul_le_one₀ hz.2.le ht.1.le ht.2.le))
  have hst : t=s := by
    apply mul_left_cancel₀ (mul_pos hz.1 hAB).ne'
    unfold minus at hs0 ht0
    linarith only [hs0,ht0]
  subst t
  have hA : 0<A := by
    have hv : 0 ≤ 1-z*(s+s-s*s) := sub_nonneg.mpr (mul_le_one₀ hz.2.le
      (by linarith only [hs.1,mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le)])
      (by linarith only [sq_nonneg (1-s)]))
    exact pos_of_mul_pos_right (by unfold minus at hq0;linarith only [hq0,hw] :
      0 < (1-z*(s+s-s*s))*A) hv
  have h2 : s ≤ 2/3 := by
    by_contra! hv
    let P := A*s^2*z
    let D := 2*A*s*z
    let R := q*C*s^2
    have hp : 0 < 3*P-D := by
      unfold P D
      linarith only [mul_pos (mul_pos (mul_pos hA hs.1) hz.1) (sub_pos.mpr hv)]
    have hQ : q*B=D-P-R := by
      unfold minus at hz0 hq0
      unfold D P R
      linarith only [hz0,hq0]
    have hE : 2*q*B*s*z=D-2*R := by
      unfold minus at hz0 hs0
      unfold D R
      linarith only [hz0,hs0]
    obtain ⟨u,hu,hu1,hu2,hu3,hg⟩ := variation (R:=R) hs hq hz hp
    have hh := hmax _ hu1 _ hu1 _ hu3 _ hu2 (plus_equal _ _ _ _ u hu)
    have he := (delta_eq A B C s z q u hu).trans (delta_linear hu hQ hE)
    exact (sub_nonpos.mpr hh).not_gt (he.symm ▸ mul_pos (sq_pos_of_pos hu) hg)
  linarith only [pow_le_pow_left₀ hs.1.le h2 2]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire.Wing
