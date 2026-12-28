import SoloLaw
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool} {U V : Batch} {X Y Z : Kernel}

lemma gentle.range (h : gentle b X) (z : Roll) : X z ∈ Set.Icc (0:ℝ) 1 := by
  rcases h.1 z with he|he <;> rw [he] <;> exact ⟨by norm_num,by norm_num⟩

lemma pin_dir {a : Axis} {x : Roll} (b : Bool) :
    Towards b (Function.update x a (!b)) (Function.update x a b) := by
  intro d hd
  by_cases h : d=a
  · simp [h]
  simpa only [Function.update_of_ne h] using hd

lemma negative (hX : gentle b X) (hY : Falls b Y) (p : Bias) :
    avg p (pair X Y) ≤ avg p X * avg p Y := by
  by_cases he : live p = ∅
  · obtain ⟨v,hv⟩ := pure_law he
    rw [hv,hv,hv];exact le_rfl
  obtain ⟨d,hd⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have h1 := negative hX hY (pin p d false)
  have h2 := negative hX hY (pin p d true)
  have h3 : avg (pin p d (!b)) X ≤ avg (pin p d b) X := by
    rw [←Extra.update_pin,←Extra.update_pin]
    exact avg_mono _ (fun x => hX.2 _ _ (pin_dir b))
  have h4 : avg (pin p d b) Y ≤ avg (pin p d (!b)) Y := by
    rw [←Extra.update_pin,←Extra.update_pin]
    exact avg_mono _ (fun x => hY _ _ (pin_dir b))
  have h5 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (p d).property.2)
  have h6 := mul_le_mul_of_nonneg_left h2 (p d).property.1
  have h7 := mul_nonneg (mul_nonneg (p d).property.1 (sub_nonneg.mpr (p d).property.2))
    (mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h4))
  rw [avg_split p d (pair X Y),avg_split p d X,avg_split p d Y]
  cases b <;> simp only [Bool.not_false,Bool.not_true] at h7 <;> linarith only [h5,h6,h7]
termination_by (live p).card
decreasing_by all_goals exact pin_live hd _

lemma conditional (hX : gentle b X) (hY : ∀ z, 0 ≤ Y z) (hf : Falls b Z)
    (hx : Uses U X) (hy : Uses V Y) (hd : Disjoint U V) (p : Bias) :
    avg p (pair (pair X Y) Z) ≤ avg p X * avg p (pair Y Z) := by
  rw [←patch_avg U p (pair (pair X Y) Z),←patch_avg U p (pair Y Z),←avg_left]
  apply avg_mono
  intro x
  let f := fun y => Z (patch U x y)
  have hl : Falls b f := by
    intro u v he
    apply hf
    intro a ha
    by_cases hh : a ∈ U
    · rw [patch,if_pos hh] at ha ⊢
      exact he _ ha
    simpa only [patch,if_neg hh] using ha
  have h1 (y : Roll) : X (patch U x y)=X y := hx _ _ (by intro a ha; simp [patch,ha])
  have h2 (y : Roll) : Y (patch U x y)=Y x :=
    hy _ _ (by intro a ha; simp [patch,Finset.disjoint_right.mp hd ha])
  have h3 (y : Roll) : pair (pair X Y) Z (patch U x y)=Y x * pair X f y := by
    rw [pair,pair,h1,h2,pair];unfold f;ring
  have h4 (y : Roll) : pair Y Z (patch U x y) = Y x * f y := by rw [pair,h2]
  simp only [h3,h4,avg_left]
  linarith only [mul_le_mul_of_nonneg_left (negative hX hl p) (hY x)]

lemma Canon.disjoint (_hc : Canon r b t X Y) :
    Disjoint (extAt r.team r.i) (extAt r.team r.j) :=
  ext_disjoint (by simp [Triangle.team]) (by simp [Triangle.team]) r.ij

lemma Canon.independent (hc : Canon r b t X Y) (p : Bias) :
    avg p (pair X Y)=avg p X*avg p Y := hc.left.indep hc.right hc.disjoint p

lemma Canon.cross (hc : Canon r b t X Y) (ht : Admissible t) (p : Bias) :
    Soft.pay t p (!b) r.teamᶜ (pair X Y) ≤ avg p X*Soft.pay t p (!b) r.teamᶜ Y ∧
    Soft.pay t p (!b) r.teamᶜ (pair X Y) ≤ avg p Y*Soft.pay t p (!b) r.teamᶜ X := by
  constructor
  · exact conditional hc.gx (fun z => (hc.gy.range z).1)
      (raw_falls ht _ _) hc.left hc.right hc.disjoint p
  rw [show pair X Y=pair Y X by funext z;exact mul_comm _ _]
  exact conditional hc.gy (fun z => (hc.gx.range z).1)
    (raw_falls ht _ _) hc.right hc.left hc.disjoint.symm p

lemma Canon.private (hc : Canon r b t X Y) :
    Uses (internal r.teamᶜ)ᶜ X ∧ Uses (internal r.teamᶜ)ᶜ Y := by
  have he (i : Player) (hi : i ∈ r.team) : extAt r.team i ⊆ (internal r.teamᶜ)ᶜ := by
    intro d hd
    apply Finset.mem_compl.mpr
    intro h
    exact (Finset.mem_compl.mp ((Finset.mem_filter.mp h).2 (Finset.mem_filter.mp hd).2.1)) hi
  exact ⟨hc.left.weaken (he _ (by simp [Triangle.team])),
    hc.right.weaken (he _ (by simp [Triangle.team]))⟩

theorem Canon.merge (hc : Canon r b t X Y) (p : Bias) :
    let A := Soft.pay t p b r.teamᶜ (pair X Y)
    let B := avg p (raw t (!b) r.teamᶜ)
    let C := Soft.pay t p (!b) r.teamᶜ (pair X Y)
    A*(B-C) ≤ value 7*(A+(B-C)) := by
  have h (z) : pair X Y z ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hc.gx.range z).1 (hc.gy.range z).1,
      mul_le_one₀ (hc.gx.range z).2 (hc.gy.range z).1 (hc.gy.range z).2⟩
  apply Pool.local_harmonic r t b p h
  intro z y he
  rw [pair,pair,hc.private.1 z y he,hc.private.2 z y he]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
