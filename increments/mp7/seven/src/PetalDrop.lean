import PetalForm
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {a : Axis} {b : Bool} {g : Kernel} {w : ℝ}
  {i j : Player} {S : Team} {s h : ℝ}

def Limited (p : Bias) (t : Tab) (S : Team) (b : Bool) (d : ℝ) :=
  ∀ j ∈ S, avg p (raw t b (S.erase j)) ≤ (1+d)*avg p (raw t b S)

lemma drop (hf : Form r b t g) (p : Bias) (hj : j ∈ r.teamᶜ) :
    avg p (raw t (!b) (spoke r.k j).valᶜ) =
      Wing.dark (prob (p r.d) b) (prob (p r.e) b) (prob (p r.f) b)*
      avg p (raw t (!b) (r.teamᶜ.erase j)) := by
  have hc : j≠r.i ∧ j≠r.j ∧ j≠r.k := by simpa [Triangle.team] using hj
  have he : (spoke r.k j).valᶜ=insert r.i (insert r.j (r.teamᶜ.erase j)) := by
    ext x
    simp only [spoke,dif_pos hc.2.2.symm,Finset.mem_compl,Finset.mem_insert,
      Finset.mem_singleton,Finset.mem_erase,Triangle.team]
    by_cases h1 : x=r.i
    · subst x;simp [r.ki.symm,hc.1.symm]
    by_cases h2 : x=r.j
    · subst x;simp [r.jk,hc.2.1.symm]
    tauto
  let V := raw t (!b) (r.teamᶜ.erase j)
  have hx (z : Roll) : raw t (!b) (spoke r.k j).valᶜ z =
      r.shadow b false (fun _ => 0) z * V z := by
    have hi : r.i ∉ insert r.j (r.teamᶜ.erase j) := by simp [Triangle.team,r.ij]
    have hj' : r.j ∉ r.teamᶜ.erase j := by simp [Triangle.team]
    have hu : raw t (!b) (spoke r.k j).valᶜ z =
        person t (!b) r.i z * (person t (!b) r.j z * V z) := by
      rw [he,raw,Finset.prod_insert hi,Finset.prod_insert hj'];rfl
    have hl (d : Axis) : lamp d b z=flag (dye b (z d)) := by
      cases b <;> cases h0 : z d <;> simp [lamp,h0,flag,dye]
    rw [hu,person_flip,person_flip,(hf.rows z).1,(hf.rows z).2.1,Triangle.shadow,
       Wing.wingGate,if_neg (by decide : false≠true),hl,hl,hl]
    ring
  have hd : Disjoint r.team (r.teamᶜ.erase j) :=
    Finset.disjoint_left.mpr fun _ hu hv => (Finset.mem_compl.mp (Finset.mem_erase.mp hv).2) hu
  have h0 : r.ArmsOnly (fun _ => 0) := fun _ _ _ => rfl
  rw [funext hx,←patch_avg (internal r.team) p _,←avg_left]
  apply congrArg (avg p)
  funext z
  have hv (y : Roll) : V (patch (internal r.team) z y)=V z :=
    (raw_sees _ _ _).on_patch hd z y
  simp only [hv,avg_right,r.shadow_law h0,Bool.false_eq_true,↓reduceIte,Soft.rebate,mul_zero,
    sub_zero,Wing.dark,V]

lemma limited_of (hf : Form r b t g) (ht : Least p t (value 7) w)
    (hs : s ∈ Set.Ioo (0:ℝ) 1) (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hd : prob (p r.d) b=s) (he : prob (p r.e) b=s*h) (hu : prob (p r.f) b=s)
    (hp : (1-s*(s*h))*avg p (raw t (!b) r.teamᶜ)=value 7/(1-side w b)) :
    Limited p t r.teamᶜ (!b) (price s h) := by
  intro j hj
  have h1 := ht.side_bound (spoke r.k j) (!b)
  rw [side_inv,drop hf p hj,hd,he,hu] at h1
  have h0 : 0 < 1-side w b := by rw [←side_inv];exact side_pos ht.weight _
  have h2 := (le_div_iff₀ h0).mpr (by rw [mul_comm];exact h1 :
      Wing.dark s (s*h) s * avg p (raw t (!b) (r.teamᶜ.erase j)) * (1-side w b) ≤ value 7)
  rw [←hp,show Wing.dark s (s*h) s=low s h by unfold Wing.dark low;ring] at h2
  apply le_of_mul_le_mul_left _ (low_pos hs hh)
  rw [←mul_assoc,price,mul_add,mul_one,mul_div_cancel₀ _ (low_pos hs hh).ne']
  unfold low at *
  linarith only [h2]

structure Data (p : Bias) (t : Tab) (i : Player) (S : Team) (b : Bool) (g : Kernel)
    (s h : ℝ) : Prop where
  adm : Admissible t
  out : i ∉ S
  four : S.card=4
  uses : Uses (star i) g
  unit : ∀ z, g z ∈ Set.Icc (0:ℝ) 1
  s_open : s ∈ Set.Ioo (0:ℝ) 1
  h_unit : h ∈ Set.Icc (0:ℝ) 1
  pos : 0 < avg p (raw t (!b) S)
  pay : Soft.pay t p (!b) S g = h * avg p (raw t (!b) S)
  front : value 7 = h*s^3*Soft.pay t p b S g
  back : value 7 = tail s h*avg p (raw t (!b) S)
  lim : Limited p t S (!b) (price s h)

theorem data_of (hw : Wing p r a) (ht : Least p t (value 7) w) (hs : r.TightTwo t p b) :
    ∃ u g h, Data p u r.k r.teamᶜ b g (prob (p r.d) b) h ∧
      prob (p r.f) b=prob (p r.d) b := by
  obtain ⟨u,g,v,hf,hg,hv,hs'⟩ := get_form hw ht hs
  obtain ⟨hB,he,hW,hz⟩ := pin_eqs hw hv hs' hf
  let B := avg p (raw u (!b) r.teamᶜ)
  let D := Soft.pay u p (!b) r.teamᶜ g
  let h := D/B
  let s := prob (p r.d) b
  have hD : D ∈ Set.Icc (0:ℝ) B := by
    refine ⟨avg_nonneg (fun z => mul_nonneg (hg z).1 (raw_nn _ _ _ z)) _,
      avg_mono _ (fun z => mul_le_of_le_one_left (raw_nn _ _ _ z) (hg z).2)⟩
  have hh : h ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg hD.1 hB.le,(div_le_one hB).mpr hD.2⟩
  have h1 : D=h*B := (div_mul_cancel₀ _ hB.ne').symm
  have h2 : prob (p r.e) b=s*h := by
    apply mul_right_cancel₀ hB.ne'
    change prob (p r.e) b*B=s*h*B
    rw [hz,mul_assoc,←h1]
  rw [h2] at hW
  have h3 : winMass u b p=value 7 := by cases b;exact hv.balancedT;exact hv.balancedH
  have h4 : winMass u (!b) p=value 7 := by cases b;exact hv.balancedH;exact hv.balancedT
  rw [first hf,he,h2] at h3
  rw [second hf,he,h2] at h4
  refine ⟨u,g,h,⟨hv.admissible,by simp [Triangle.team],
    by rw [Finset.card_compl,r.team_card];rfl,?_,hg,prob_live hw.ld _,hh,hB,h1,?_,?_,
    limited_of hf hv (prob_live hw.ld b) hh rfl h2 he hW⟩,he⟩
  · exact hf.arms.weaken (fun _ h0 => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp h0).2.1⟩)
  · rw [←h3];unfold s;ring
  · rw [←h4]
    change Wing.dark s (s*h) s * B - s*s*(1-s*h)*D=tail s h * B
    rw [h1]
    unfold Wing.dark tail
    ring

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
