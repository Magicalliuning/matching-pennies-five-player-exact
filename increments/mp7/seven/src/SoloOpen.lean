import SoloBudget
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {w : ℝ} {b : Bool} {X Y : Kernel}
 {m n x y h : ℝ} {S : Team}

def head (t : Tab) (p : Bias) (b : Bool) (S : Team) (X Y : Kernel) :=
  Soft.pay t p b S (pair X Y)
def back (t : Tab) (p : Bias) (b : Bool) (S : Team) := avg p (raw t (!b) S)
def crossPay (t : Tab) (p : Bias) (b : Bool) (S : Team) (X : Kernel) :=
  Soft.pay t p (!b) S X

structure Study (p : Bias) (t : Tab) (S : Team) (b : Bool) (X Y : Kernel) (x y h : ℝ) : Prop where
  four : S.card=4
  useX : Uses (internal S)ᶜ X
  useY : Uses (internal S)ᶜ Y
  Xunit : ∀ z, X z=0 ∨ X z=1
  Yunit : ∀ z, Y z=0 ∨ Y z=1
  indep : avg p (pair X Y)=avg p X * avg p Y
  valid : Accounts x y (head t p b S X Y) (back t p b S) (crossPay t p b S (pair X Y))
    (crossPay t p b S X) (crossPay t p b S Y) (avg p X) (avg p Y) h

lemma Study.reverse (H : Study p t S b X Y x y h) : Study p t S b Y X y x h := by
  have he : pair Y X=pair X Y := by funext z;exact mul_comm _ _
  exact ⟨H.four,H.useY,H.useX,H.Yunit,H.Xunit,
    by rw [he,H.indep,mul_comm],by unfold head;rw [he];exact H.valid.reverse⟩

theorem gather (hr : OpenTip p r) (ht : Least p t (value 7) w)
    (hc : Canon r b t X Y) (hd : Forces t p r.d b) (hf : Forces t p r.f b) :
    ∃ h, Study p t r.teamᶜ b X Y (prob (p r.d) b) (prob (p r.f) b) h := by
  have hi := hd.cost hr.ld ht
  have hj := hf.cost hr.lf ht
  have hk := ht.side_bound r.e (!b)
  rw [hc.omit_i] at hi
  rw [hc.omit_j] at hj
  rw [side_inv,hc.omit_both] at hk
  have h1 : value 7=winMass t b p := by cases b;exact ht.balancedT.symm;exact ht.balancedH.symm
  have h2 : value 7=winMass t (!b) p := by cases b;exact ht.balancedH.symm;exact ht.balancedT.symm
  have hB : 0 < avg p (raw t (!b) r.teamᶜ) :=
    lt_of_lt_of_le ((lt_trans (by norm_num [Vlo] : 0<Vlo) lower_numeric).trans_eq h2)
      (avg_mono p (win_le_raw t (!b) _))
  have hU : 0 ≤ Soft.pay t p (!b) r.teamᶜ X :=
    avg_nonneg (fun z => mul_nonneg (hc.gx.range z).1 (raw_nn _ _ _ z)) _
  rw [hc.plus] at h1
  rw [hc.minus] at h2
  have hh := hc.cross ht.admissible p
  obtain ⟨h,ha⟩ := book (prob_live hr.ld b) (prob_live hr.lf b) hB hU
    (by rw [←side_inv];exact side_pos ht.weight _) (hr.weight ht hd hf) hi hj hk h1 h2
    (hc.merge p) hh.1 hh.2
  exact ⟨h,by rw [Finset.card_compl,r.team_card];rfl,hc.private.1,hc.private.2,
    hc.gx.1,hc.gy.1,hc.independent p,ha⟩

theorem OpenTip.study (hr : OpenTip p r) (ht : Least p t (value 7) w) :
    ∃ u S b X Y x y h, Study p u S b X Y x y h ∧ x≤y := by
  obtain ⟨u,f,g,b,v,hc,hv,hd,hf⟩ := hr.renew ht
  obtain ⟨h,hh⟩ := gather hr hv hc hd hf
  rcases le_total (prob (p r.d) b) (prob (p r.f) b) with he|he
  · exact ⟨_,_,_,_,_,_,_,_,hh,he⟩
  exact ⟨_,_,_,_,_,_,_,_,hh.reverse,he⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
