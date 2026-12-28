import PorchGame
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {p : Bias} {t : Tab} {i j : Player} {S U T : Team} {b : Bool} {g : Kernel}
  {z h s : ℝ}

structure Restricted (p : Bias) (t : Tab) (i : Player) (S : Team) (b : Bool) (g : Kernel)
    (h d : ℝ) : Prop where
  adm : Admissible t
  out : i∉S
  four : S.card=4
  uses : Uses (star i) g
  unit : ∀ z, g z∈Set.Icc (0:ℝ) 1
  pos : 0 < avg p (raw t (!b) S)
  pay : Soft.pay t p (!b) S g=h*avg p (raw t (!b) S)
  lim : Limited p t S (!b) d
  fee_nn : 0≤d

theorem Restricted.bill_fee {d : ℝ} (H : Restricted p t i S b g h d) (hu : U ⊆ S)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (he : bill p i b U g=comparison p i b U*(1-z^4)) :
    bill p i b U g ≤ h + d*fee (comparison p i b U) z := by
  let B := avg p (raw t (!b) S)
  let v := fun x => weightRow p t i (!b) x
  let f := probRow p i b
  let a := charge U f z
  have hd := H.fee_nn
  have h0 (j : Player) (hj : j ∈ S) :
      avg p (fun x => a j*(removed S (v x) j-whole S (v x))) ≤ a j*(d * B) := by
    have ht : i ∉ S.erase j := fun hh => H.out (Finset.mem_erase.mp hh).2
    rw [avg_left,avg_sub]
    change a j*(avg p (fun x => whole (S.erase j) (weightRow p t i (!b) x)) -
      avg p (fun x => whole S (weightRow p t i (!b) x))) ≤ _
    rw [avg_star H.adm ht,avg_star H.adm H.out]
    apply mul_le_mul_of_nonneg_left _ (charge_nn (row_ok p i b) hz U j)
    unfold B
    linarith only [H.lim j hj]
  have h1 := Finset.sum_le_sum h0
  rw [←avg_over p (fun j x => a j*(removed S (v x) j-whole S (v x))),←Finset.sum_mul] at h1
  have h2 := (avg_mono p (local_fee H.adm H.out H.four hu H.unit hz he)).trans h1
  have h3 (x y : Roll) : g y * raw t (!b) S (swapIn i x y) =
      g (swapIn i x y) * raw t (!b) S (swapIn i x y) :=
    congrArg (fun a => a*raw t (!b) S (swapIn i x y)) (H.uses _ _ (fun d hd =>
      by simp [swapIn,(Finset.mem_filter.mp hd).2]))
  have hh : avg p (fun x => avg p (fun y => g y * raw t (!b) S (swapIn i x y)))=
      h*B := by
    simp only [h3]
    exact (avg_swap i p (fun y => g y*raw t (!b) S y)).trans H.pay
  rw [avg_sub,avg_left,avg_star H.adm H.out,hh] at h2
  have h4 : ∑ j ∈ S, a j ≤ fee (comparison p i b U) z :=
    charge_total H.four hu (row_ok p i b) hz
  have h5 : bill p i b U g * B - h*B ≤ fee (comparison p i b U) z*(d*B) :=
    h2.trans (mul_le_mul_of_nonneg_right h4 (mul_nonneg hd H.pos.le))
  apply le_of_mul_le_mul_right _ H.pos
  unfold B at h5
  linarith only [h5]
lemma Restricted.up_fee {c h₀ : ℝ} (H : Restricted p t i S b g h₀ (price s h))
    (h0 : h₀≤h) (hpos : 0<gain s h) (hc : c ∈ Set.Icc (0:ℝ) (1/2))
    (hF : Fits s h (avg p g) c) (hu : U ⊆ S) :
    bill p i b U g ^ 2 ≤ comparison (shift p b c hc) i b U *
      (target*(1-c*h)/(gain s h*(1-c*avg p g)))^2 := by
  obtain ⟨hb,hl⟩ := bill_ok p b (hu.trans (neighbors H.out)) H.unit
  have hp := Soft.cmp_in p b i U
  rcases hp.1.eq_or_lt with e|e
  · rw [le_antisymm (hb.2.trans e.ge) hb.1,zero_pow (by decide : 2≠0)]
    exact mul_nonneg (Soft.cmp_in _ _ _ _).1 (sq_nonneg _)
  obtain ⟨z,hz,he⟩ := gap_root e hb
  have hs := (H.bill_fee hu hz he).trans (add_le_add h0 le_rfl)
  rw [he] at hl hs ⊢
  have ha := hF _ ⟨e,hp.2⟩ z hz hl hs
  have h0 := mul_pos hpos (cp hc (Soft.avg_unit p H.unit).2)
  rw [div_pow,←mul_div_assoc,le_div_iff₀ (pow_pos h0 _),←mul_pow]
  exact ha.trans (mul_le_mul_of_nonneg_right (raise _ _ _ _ hc) (sq_nonneg _))


lemma from_chart {k : Band} {u : Tree} {c m : ℝ} (hs : s ∈ Set.Ioc (2/3:ℝ) 1)
    (hh : h ∈ Set.Ioc (0:ℝ) 1) (hs' : s<1)
    (hm : m∈Set.Icc (0:ℝ) 1) (hg : 0 < gain s h)
    (hb : m ∈ Set.Icc k.a k.d) (ht : verify k root u=true)
    (hc : c∈Set.Icc (0:ℝ) (1/2)) (he : c=k.c) :
    Fits s h m c := by
  subst c
  intro x hx z hz hu hv
  rcases hz.2.eq_or_lt with he|he
  · rw [he]
    norm_num
    exact mul_nonneg (up_ok hc ⟨hx.1.le,hx.2⟩).1 (sq_nonneg _)
  obtain ⟨d,hd,hr⟩ := in_tree (root_has hs hh hx ⟨hz.1,he⟩) ht
  exact fits_bound hd hr ⟨by linarith [hs.1],hs'⟩ ⟨hh.1.le,hh.2⟩ hg hb hm.2 hc hx hz hu hv

lemma split_law {m : ℝ} (hs : s ∈ Set.Ioc (2/3:ℝ) 1)
    (hh : h ∈ Set.Ioc (0:ℝ) 1) (hs' : s<1)
    (hm : m∈Set.Icc (0:ℝ) 1) (hg : 0 < gain s h) :
    ∃ c ∈ Set.Icc (0:ℝ) (1/2), Fits s h m c ∧
      ((c=0 ∧ m≤3/5) ∨ 11/50 ≤ c) := by
  rcases le_or_gt m (3/5) with h1|h1
  · have hc : band1.c ∈ Set.Icc (0:ℝ) (1/2) := by norm_num [band1,Band.c,precision,grid]
    refine ⟨_,hc,from_chart hs hh hs' hm hg ?_ checked1 hc rfl,.inl ⟨?_,h1⟩⟩
    · norm_num [band1,Band.a,Band.d,precision,grid]
      exact ⟨hm.1,h1⟩
    · norm_num [band1,Band.c,precision,grid]
  rcases le_or_gt m (33/50) with h2|h2
  · have hc : band2.c ∈ Set.Icc (0:ℝ) (1/2) := by norm_num [band2,Band.c,precision,grid]
    refine ⟨_,hc,from_chart hs hh hs' hm hg ?_ checked2 hc rfl,.inr ?_⟩
    · norm_num [band2,Band.a,Band.d,precision,grid]
      exact ⟨h1.le,h2⟩
    · norm_num [band2,Band.c,precision,grid]
  rcases le_or_gt m (18/25) with h3|h3
  · have hc : band3.c ∈ Set.Icc (0:ℝ) (1/2) := by norm_num [band3,Band.c,precision,grid]
    refine ⟨_,hc,from_chart hs hh hs' hm hg ?_ checked3 hc rfl,.inr ?_⟩
    · norm_num [band3,Band.a,Band.d,precision,grid]
      exact ⟨h2.le,h3⟩
    · norm_num [band3,Band.c,precision,grid]
  have hc : band4.c ∈ Set.Icc (0:ℝ) (1/2) := by norm_num [band4,Band.c,precision,grid]
  refine ⟨_,hc,from_chart hs hh hs' hm hg ?_ checked4 hc rfl,.inr ?_⟩
  · norm_num [band4,Band.a,Band.d,precision,grid]
    exact ⟨h3.le,hm.2⟩
  · norm_num [band4,Band.c,precision,grid]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
