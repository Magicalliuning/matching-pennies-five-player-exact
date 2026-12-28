import PoolWing
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Extra
noncomputable section

variable {r : Triangle} {p : Bias} {t : Tab} {b : Bool} {g : Kernel}

lemma raw_mean (r : Triangle) (p : Bias) (t : Tab) (b c : Bool) (s z : I)
    (f : Gate) (x : Roll) :
    avg (retune r p b s z) (raw (rally r t b f x) c r.teamᶜ) =
    block t p c r.teamᶜ x := by
  rw [retune_raw,funext (rally_raw r t b c f x)]
  rfl

lemma on_column (r : Triangle) (t : Tab) (b : Bool) (f : Gate) (p : Bias) (s z : I) :
    outcome (rally r t b f) (retune r p b s z) p b =
      (s:ℝ)^2*z*good p (block t p b r.teamᶜ) f := by
  obtain ⟨h1,h2,h3⟩ := retune_inner r p b s z
  unfold outcome
  have he (x : Roll) : winMass (rally r t b f x) b (retune r p b s z) =
      (s:ℝ)^2*z*((f x:ℝ)*block t p b r.teamᶜ x) := by
    rw [Petal.first (rally_form _ _ _ _ _),h1,h2,h3,Soft.pay,avg_left,raw_mean]
    ring
  rw [funext he,avg_left]
  rfl

lemma off_column (r : Triangle) (t : Tab) (b : Bool) (f : Gate) (p : Bias) (s z : I) :
    outcome (rally r t b f) (retune r p b s z) p (!b) =
      (1-(z:ℝ)*(2*s-(s:ℝ)^2))*avg p (raw t (!b) r.teamᶜ) -
      (s:ℝ)^2*(1-z)*good p (block t p (!b) r.teamᶜ) f := by
  obtain ⟨h1,h2,h3⟩ := retune_inner r p b s z
  have he (x : Roll) : winMass (rally r t b f x) (!b) (retune r p b s z) =
      (1-(z:ℝ)*(2*s-(s:ℝ)^2))*block t p (!b) r.teamᶜ x -
      (s:ℝ)^2*(1-z)*((f x:ℝ)*block t p (!b) r.teamᶜ x) := by
    rw [Petal.second (rally_form _ _ _ _ _),h1,h2,h3,Soft.pay,avg_left,raw_mean]
    unfold Wing.dark;ring
  have ht : avg p (block t p (!b) r.teamᶜ) = avg p (raw t (!b) r.teamᶜ) :=
    patch_avg _ _ _
  rw [outcome,funext he,avg_sub,avg_left,avg_left,ht]
  rfl

def shade (B C s z : ℝ) := (1-z*(2*s-s^2))*B-s^2*(1-z)*C

theorem wing_gate (r : Triangle) (t : Tab) (b : Bool) (p : Bias)
    (hg : ∀ z, g z ∈ Set.Icc (0:ℝ) 1) (hu : Uses (internal r.teamᶜ)ᶜ g)
    {s z : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    min (s^2*z*Soft.pay t p b r.teamᶜ g)
      (shade (avg p (raw t (!b) r.teamᶜ)) (Soft.pay t p (!b) r.teamᶜ g) s z) ≤ value 7 := by
  let f : Gate := fun x => ⟨g x,hg x⟩
  let S : I := ⟨s,hs⟩
  let Z : I := ⟨z,hz⟩
  have hh : min (outcome (rally r t b f) (retune r p b S Z) p b)
      (outcome (rally r t b f) (retune r p b S Z) p (!b)) ≤ value 7 := by
    have hv := ceiling (rally r t b f) (retune r p b S Z) p (rally_ok _ _ _ _)
    cases b
    · rw [min_comm];exact hv
    · exact hv
  have he (c : Bool) : good p (block t p c r.teamᶜ) f=Soft.pay t p c r.teamᶜ g :=
    unpatch hu t p c
  rw [on_column,off_column,he,he] at hh
  exact hh

lemma shade_tight {A B C s z v : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) (hv : 0<v)
    (he : s^2*z*A=v)
    (h : ∀ z ∈ Set.Icc (0:ℝ) 1, min (s^2*z*A) (shade B C s z) ≤ v) :
    shade B C s z ≤ v := by
  by_contra! hn
  have ha : 0 < s^2*A := by
    apply pos_of_mul_pos_right _ hz.1
    linarith only [he,hv]
  obtain ⟨u,hu,h1,h2⟩ := common_step (sub_pos.mpr hz.2) (sub_pos.mpr hn)
    (-1) (s^2*C-(2*s-s^2)*B)
  have hh := h (z+u) ⟨add_nonneg hz.1 hu.le,by linarith only [h1]⟩
  apply hh.not_gt
  rw [lt_min_iff]
  unfold shade at *
  exact ⟨by linarith only [mul_pos hu ha,he],by linarith only [h2]⟩

theorem wing_tight (r : Triangle) (t : Tab) (b : Bool) (p : Bias)
    (hg : ∀ z, g z ∈ Set.Icc (0:ℝ) 1) (hu : Uses (internal r.teamᶜ)ᶜ g)
    {s z : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (he : s^2*z*Soft.pay t p b r.teamᶜ g=value 7) :
    shade (avg p (raw t (!b) r.teamᶜ)) (Soft.pay t p (!b) r.teamᶜ g) s z ≤ value 7 :=
  shade_tight hz (lt_trans (by norm_num [Vlo]) lower_numeric) he
    (fun _ h => wing_gate r t b p hg hu hs h)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool
