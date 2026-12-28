import OppositeMany
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Opposition
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p q : Bias} {r : Triangle} {t t' : Tab} {i l : Player} {S : Team}
  {d e f : Axis} {b c : Bool} {x y w : ℝ}

lemma low_j (h : Live p t r b) (ht : Least p t (value 7) w)
    {z : Roll} (hz : Wins t p b z) (he : z r.e=(!b))
    (hn : ∀ d, Clashes p t r b d → z d≠b) :
    0 < v r t p b (!b) := by
  obtain ⟨w',ht',_⟩ := h.replace ht
  let x := Function.update z r.f (!b)
  have hx : 0<mass p x := update_support h.lf hz.1 _
  have hR : R r t b (!b) z=1 := by
    rw [R,right_read _ _ (h.ff z hz) he,hz.person_one ht.admissible]
  have h0 : person (decorate r t b) (!b) r.j x=1 := by
    rw [person_flip,(decor r ht.admissible b x).2.1]
    cases b <;> simp [x,lamp]
  have hv (d : Axis) (hd : d∈ports p r.j) (hf : Forces (decorate r t b) p d (!b)) :
      x d=(!b) := by
    have hh : Forces t p d (!b) := fun y hy => hf y ⟨hy.1,by
      rw [h.keep ht _ _ hy];exact zero_lt_one⟩
    have hu := hn d (clash_of h ht hd hh)
    by_cases e : d=r.f
    · simp [x,e]
    rw [show x d=z d from Function.update_of_ne e _ _]
    cases b <;> cases hy : z d <;> simp [hy] at hu ⊢
  obtain ⟨y,hy,hs⟩ := (visible_iff ht' hx).mpr ⟨h0,hv⟩
  have hL : R r t b (!b) y=1 := by
    rw [←hR]
    apply (mode r ht.admissible b (!b)).right
    intro d hd
    have h1 := (Finset.mem_filter.mp hd).2
    rw [hs d h1.1]
    exact Function.update_of_ne (show d≠r.f by
      intro he;exact h1.2 (he ▸ r.in_team.2.2)) _ _
  have hY := no_extra ht (decorate_ok r ht.admissible b) (h.keep ht) hy
  have hw : 0<raw t (!b) r.teamᶜ y := hY.2.trans_le (win_le_raw _ _ _ _)
  unfold v crossPay Soft.pay
  apply avg_atom (fun z => mul_nonneg ((mode r ht.admissible b (!b)).gy.range z).1
    (raw_nn _ _ _ _)) hy.1
  unfold R at hL
  rw [hL,one_mul]
  exact hw

theorem zero_many (h : Live p t r b) (ht : Least p t (value 7) w)
    (he : v r t p b (!b)=0) : Many p t r b := by
  apply Need.many _ h ht
  intro z hz hh
  by_contra! hn
  exact he.not_gt (low_j h ht hz hh hn)

lemma flip (h : Live p t r b) : ∃ q : Triangle, Live p t q b ∧
    q.i=r.j ∧ q.j=r.i ∧ q.k=r.k ∧ q.d=r.f ∧ q.f=r.d ∧ q.e=r.e ∧ q.team=r.team := by
  let q : Triangle := ⟨r.j,r.i,r.k,r.ij.symm,r.ki.symm,r.jk.symm⟩
  have hd : q.d=r.f := spoke_symm r.jk
  have he : q.e=r.e := spoke_symm r.ij
  have hf : q.f=r.d := spoke_symm r.ki
  refine ⟨q,⟨fun i hi => (h.tip i hi).symm,hd ▸ h.lf,hf ▸ h.ld,he ▸ h.flex,
    hd ▸ h.ff,hf ▸ h.fd⟩,rfl,rfl,rfl,hd,hf,he,?_⟩
  ext i
  simp [Triangle.team,q]
  tauto


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Opposition
