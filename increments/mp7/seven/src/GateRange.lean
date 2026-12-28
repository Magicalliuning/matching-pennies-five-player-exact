import GateTree
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

open Cubes Cubes.Law

variable {p : Bias} {t : Tab} {r : Triangle} {w d x y h s : ℝ} {b c : Bool}
  {F G : Kernel} {S : Team}

lemma two_values (hx : x∈Set.Ioo (0:ℝ) 1) (hy : y∈Set.Ioo (0:ℝ) 1)
    (hxy : x≤y) (hs : s∈Set.Ioc (0:ℝ) (31/100)) :
    40000*x*(x*y)*J x y s*theta x y s ≤ 619*score x y s 0 ∧
    40000*x*(x*y)*J x y s*theta x y s ≤ 619*score x y s (x*s) := by
  have ha : Law.on start (Porch.atP s x y) := by
    norm_num [Law.on,start,Porch.atP,Petal.Segment.inside]
    exact ⟨⟨hs.1,by linarith only [hs.2]⟩,⟨div_pos hx.1 hy.1,(div_le_one hy.1).mpr hxy⟩,
      hy.1,hy.2.le⟩
  obtain ⟨B,_,hp,hc⟩ := cover ha check
  rw [cut,Bool.and_eq_true] at hc
  have h0 := Law.nonneg hp hc.1
  have h1 := Law.nonneg hp hc.2
  simp only [Porch.L,pol,pre,post,Law.minus,eval,Porch.atP,
    div_mul_cancel₀ _ hy.1.ne',Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,
    Bool.false_eq_true,↓reduceIte] at h0 h1
  unfold score curve budgetLow J dark span off theta
  constructor
  · linarith only [mul_nonneg hx.1.le h0]
  linarith only [mul_nonneg hx.1.le h1]

lemma cut_below (hx : x∈Set.Ioo (0:ℝ) 1) (hy : y∈Set.Ioo (0:ℝ) 1)
    (hxy : x≤y) (hs : s∈Set.Ioc (0:ℝ) (31/100)) {z : ℝ} (hz : z∈Set.Icc (0:ℝ) (x*s)) :
    40000*x*(x*y)*J x y s*theta x y s ≤ 619*score x y s z := by
  obtain ⟨h0,h1⟩ := two_values hx hy hxy hs
  have h2 : (x*s-z)*score x y s 0 + z*score x y s (x*s) ≤ (x*s)*score x y s z := by
    unfold score curve budgetLow
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.2.le)
      (mul_pos hx.1 hs.1).le) hz.1) (sub_nonneg.mpr hz.2)]
  apply le_of_mul_le_mul_left _ (mul_pos hx.1 hs.1)
  linarith only [h2,mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hz.2),
    mul_le_mul_of_nonneg_left h1 hz.1]

theorem Booking.large (H : Booking r t p b x y s) (e : Entries r t p b x y d)
    (hxy : x≤y) : 31/100 < s := by
  obtain ⟨z,hz,h0⟩ := H.necessary e
  by_contra! he
  exact (not_lt_of_ge (cut_below H.xpos H.ypos hxy ⟨H.range.1,he⟩ hz)) h0

lemma Live.flip (h : Live p t r b) :
    ∃ u : Triangle, Live p t u b ∧ u.d=r.f ∧ u.f=r.d := by
  let u : Triangle := ⟨r.j,r.i,r.k,r.ij.symm,r.ki.symm,r.jk.symm⟩
  have hd : u.d=r.f := spoke_symm r.jk
  have he : u.e=r.e := spoke_symm r.ij
  have hf : u.f=r.d := spoke_symm r.ki
  refine ⟨u,⟨fun i hi => (h.tip i hi).symm,hd ▸ h.lf,hf ▸ h.ld,he ▸ h.flex,
    hd ▸ h.ff,hf ▸ h.fd⟩,hd,hf⟩

theorem Live.extract (h : Live p t r b) (ht : Least p t (value 7) w) :
    ∃ (q : Triangle) (x y s d : ℝ), Live p t q b ∧
      x=prob (p q.d) b ∧ y=prob (p q.f) b ∧ x≤y ∧
      Entries q t p b x y d ∧ Booking q t p b x y s ∧ 31/100 < s ∧ s≤1 := by
  have ho : ∃ q : Triangle, Live p t q b ∧ prob (p q.d) b≤prob (p q.f) b := by
    rcases le_total (prob (p r.d) b) (prob (p r.f) b) with h1|h1
    · exact ⟨r,h,h1⟩
    obtain ⟨q,hq,hx,hy⟩ := h.flip
    exact ⟨q,hq,by rw [hx,hy];exact h1⟩
  obtain ⟨q,hq,hl⟩ := ho
  obtain ⟨z,hz,hg⟩ := hq.replace ht
  have he := entries ht.admissible hg hz
  obtain ⟨s,hs⟩ := he.booking (hg.strict hz)
  exact ⟨q,_,_,s,_,hq,rfl,rfl,hl,he,hs,hs.large he hl,hs.range.2⟩


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
