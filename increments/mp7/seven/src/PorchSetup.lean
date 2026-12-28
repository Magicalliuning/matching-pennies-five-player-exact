import PorchDrop
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {r : Triangle} {p : Bias} {t : Tab} {w : ℝ} {b : Bool} {F G : Kernel}
    {i : Player} {S : Team} {s x y m n : ℝ}

def rateDrop (s x y : ℝ) := 1-(s*x)*(s*y)-(s*x)*(1-s*y)*s

structure Setup (p : Bias) (t : Tab) (i : Player) (S : Team) (b : Bool)
    (F G : Kernel) (s x y : ℝ) : Prop where
  range : Range s x y
  adm : Admissible t
  four : S.card=4
  out : i ∉ S
  fst : Uses (internal S)ᶜ F
  blind : Uses (star i)ᶜ F
  snd : Uses (star i) G
  fb : ∀ z, F z=0 ∨ F z=1
  gb : ∀ z, G z=0 ∨ G z=1
  m : y ≤ avg p F
  n : x ≤ avg p G
  improved : 1-pen s x y ≤ avg p F
  pos : 0 < back t p b S
  bright : value 7=s^3*x*y*head t p b S F G
  dull : value 7=J s x y*back t p b S
  first : crossPay t p b S F=y*back t p b S
  second : crossPay t p b S G=x*back t p b S
  total : x*y*(1+s-s*x-s*y)*back t p b S ≤ W s x y*crossPay t p b S (pair F G)
  drop : ∀ l∈S, rateDrop s x y*(back t p b (S.erase l)-back t p b S) ≤
    (s*x)*(s*y)*(1-s*y)*back t p b S

lemma reverse_full (h : Full r b p t) : ∃ u : Triangle, Full u b p t ∧ u.d=r.f ∧ u.f=r.d := by
  let u : Triangle := ⟨r.j,r.i,r.k,r.ij.symm,r.ki.symm,r.jk.symm⟩
  have hd : u.d=r.f := spoke_symm r.jk
  have he : u.e=r.e := spoke_symm r.ij
  have hf : u.f=r.d := spoke_symm r.ki
  refine ⟨u,⟨fun i hi => (h.tip i hi).symm,hd ▸ h.lf,he ▸ h.le,hf ▸ h.ld,
    hd ▸ h.ff,he ▸ h.fe,hf ▸ h.fd⟩,hd,hf⟩

lemma setup_of (hc : Frame r b t F G) (hr : Full r b p t) (ht : Least p t (value 7) w)
    (hs : prob (p r.e) b=s) (hx : prob (p r.d) b=s*x) (hy : prob (p r.f) b=s*y)
    (h : Range s x y) : Setup p t r.j r.teamᶜ b F G s x y := by
  have hm := hc.pins hr ht
  dsimp only at hm
  rw [hx,hy,hs] at hm
  obtain ⟨h1,h2,_⟩ := hm
  have hh := h.hs.1
  have he : crossPay t p b r.teamᶜ F=y*back t p b r.teamᶜ :=
    mul_left_cancel₀ hh.ne' (h1.trans (mul_assoc _ _ _))
  have hh' : crossPay t p b r.teamᶜ G=x*back t p b r.teamᶜ :=
    mul_left_cancel₀ hh.ne' (h2.trans (mul_assoc _ _ _))
  have h0 : value 7=winMass t (!b) p := by cases b;exact ht.balancedH.symm;exact ht.balancedT.symm
  have hB : 0 < back t p b r.teamᶜ :=
    lt_of_lt_of_le ((lt_trans (by norm_num [Vlo] : 0<Vlo) lower_numeric).trans_eq h0)
      (avg_mono p (win_le_raw t (!b) _))
  have hc1 := hc.share_bound hr ht
  dsimp only at hc1
  rw [hs,hx,hy] at hc1
  have hxy : s*x*(s*y)<s := (mul_lt_of_lt_one_right h.p.1 h.q.2).trans_le
    (mul_le_of_le_one_right hh.le h.hx.2)
  have hu := strong_floor h.p.1 hh hxy hB hc1 (hc.cross ht.admissible p).1 h2
  have hf := sparse_of (X:=F) (by simp [Triangle.team]) (by simp [Triangle.team]) r.ij hc.left
  refine ⟨h,ht.admissible,by rw [Finset.card_compl,r.team_card];rfl,by simp [Triangle.team],
    hf.1,hf.2,?_,hc.gx.1,hc.gy.1,?_,?_,?_,hB,?_,?_,he,hh',?_,?_⟩
  · exact hc.right.weaken (fun d hd => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hd).2.1⟩)
  · apply le_of_mul_le_mul_right _ hB
    rw [←he];exact negative hc.gx (raw_falls ht.admissible _ _) _
  · apply le_of_mul_le_mul_right _ hB
    rw [←hh'];exact negative hc.gy (raw_falls ht.admissible _ _) _
  · have hw : pen s x y=(1-s*y)*(s-s*y)/(s-s*x*(s*y)) := by
      have hp := h.wpos
      have hr := sub_pos.mpr hxy
      unfold pen
      rw [div_eq_div_iff hp.ne' hr.ne']
      unfold W;ring
    rwa [hw]
  · have hp : value 7=winMass t b p := by cases b;exact ht.balancedT.symm;exact ht.balancedH.symm
    rw [hp,hc.plus,hs,hx,hy];ring
  · have hp := hc.dark hr ht
    rw [hx,hy] at hp
    exact hp
  · apply le_of_mul_le_mul_left _ (pow_pos hh 2)
    unfold share shared at hc1
    unfold W
    linarith only [hc1]
  intro l hl
  have hv := drop_right hc hr ht hl
  dsimp only at hv
  rw [hx,hy,hs] at hv
  exact hv

theorem prepared (hr : Full r b p t) (ht : Least p t (value 7) w) :
    ∃ u i S F G s x y, Setup p u i S b F G s x y := by
  have ho : ∃ j, Full j b p t ∧ prob (p j.d) b ≤ prob (p j.f) b := by
    rcases le_total (prob (p r.d) b) (prob (p r.f) b) with he|he
    · exact ⟨r,hr,he⟩
    obtain ⟨j,hj,h1,h2⟩ := reverse_full hr
    exact ⟨j,hj,by rw [h1,h2];exact he⟩
  obtain ⟨j,hj,h0⟩ := ho
  obtain ⟨u,F,G,k,hc,hk,hf⟩ := hj.renew ht
  obtain ⟨h1,h2⟩ := hc.sides hf hk
  have hs := prob_live hf.le b
  let s := prob (p j.e) b
  let x := prob (p j.d) b / s
  let y := prob (p j.f) b / s
  have hx : prob (p j.d) b=s*x := (mul_div_cancel₀ _ hs.1.ne').symm
  have hy : prob (p j.f) b=s*y := (mul_div_cancel₀ _ hs.1.ne').symm
  exact ⟨u,j.j,j.teamᶜ,F,G,s,x,y,setup_of hc hf hk rfl hx hy
    ⟨hs,⟨div_pos (prob_live hf.ld b).1 hs.1,(div_le_one hs.1).mpr h1⟩,
    ⟨div_pos (prob_live hf.lf b).1 hs.1,(div_le_one hs.1).mpr h2⟩,
    div_le_div_of_nonneg_right h0 hs.1.le⟩⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
