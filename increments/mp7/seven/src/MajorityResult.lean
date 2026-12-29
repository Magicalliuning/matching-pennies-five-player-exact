import MajorityPrice
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Majority
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {p : Bias} {t : Tab} {i j k l : Player} {w : ℝ} {b : Bool} {S : Team}

lemma zero_fee (b : Bool) (hs : S⊆nbrs i) (hc : 0=comparison p i b S) :
    fee t p i b S=0 := by
  have hh := cyl_range t p b hs
  unfold fee
  rw [le_antisymm (hh.2.trans_eq hc.symm) hh.1]
  norm_num

theorem impossible (T : Triple p i j k l) (H : Least p t (value 7) w)
    (U : Unforced p t i) : False := by
  obtain ⟨A,hA,ha⟩ := maxima T t true
  obtain ⟨B,hB,hb⟩ := maxima T t false
  have hl := H.passes i (changed p) _ _ ha hb
  have hu : (619/1000:ℝ)^2<4*fee t p i true A*fee t p i false B := by
    linarith only [hl]
  rcases (Soft.cmp_in p true i A).1.eq_or_lt with ea|ea
  · rw [zero_fee true hA ea] at hu; norm_num at hu
  rcases (Soft.cmp_in p false i B).1.eq_or_lt with eb|eb
  · rw [zero_fee false hB eb] at hu; norm_num at hu
  have h1 := T.cylinder_le H U true A
  have h2 := T.cylinder_le H U false B
  have ha' := pow_le_pow_left₀ (cyl_range t p true hA).1 h1 2
  have hb' := pow_le_pow_left₀ (cyl_range t p false hB).1 h2 2
  have he := mul_le_mul ha' hb' (sq_nonneg _) (sq_nonneg _)
  have hc := certificate T.x T.y T.z (has A j) (has A k) (has A l) (has B j) (has B k) (has B l)
  unfold fee at hu
  rw [mul_assoc,div_mul_div_comm,←mul_div_assoc,lt_div_iff₀
    (mul_pos (cmp_pos T true hA ea) (cmp_pos T false hB eb)),cmp T true hA ea,cmp T false hB eb] at hu
  simp only [prob,Bool.false_eq_true,↓reduceIte] at hu he
  linarith only [hu,he,hc]

lemma triple (hi : (ports p i).card=3) (hh : ∀ d∈ports p i, Mid (p d)) :
    ∃ j k l, Triple p i j k l := by
  have hf : (fan p i).card=3 := by rw [fan_card,hi]
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0<(fan p i).card by omega)
  have hh' : ((fan p i).erase j).card=2 := by rw [Finset.card_erase_of_mem hj,hf]
  obtain ⟨k,l,hkl,he⟩ := Finset.card_eq_two.mp hh'
  have hk := Finset.mem_erase.mp (show k∈(fan p i).erase j by rw [he];simp)
  have hl := Finset.mem_erase.mp (show l∈(fan p i).erase j by rw [he];simp)
  have h1 := mem_fan.mp hj
  have h2 := mem_fan.mp hk.2
  have h3 := mem_fan.mp hl.2
  refine ⟨j,k,l,h1,h2,h3,hk.1.symm,hl.1.symm,hkl,?_,hh _ h1.ports,hh _ h2.ports,hh _ h3.ports⟩
  intro d hd
  obtain ⟨m,hm,hdm⟩ := spoke_eq hd
  have hs := mem_fan.mpr hm
  rw [←Finset.insert_erase hj,he] at hs
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl|rfl|rfl <;> simp [hdm]

theorem off_mid (H : Least p t (value 7) w) (hi : (ports p i).card=3)
    (U : Unforced p t i) : ∃ d∈ports p i, (p d:ℝ)<1/3 ∨ 2/3<(p d:ℝ) := by
  by_contra! hn
  obtain ⟨j,k,l,T⟩ := triple hi (fun d hd => hn d hd)
  exact impossible T H U

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Majority
