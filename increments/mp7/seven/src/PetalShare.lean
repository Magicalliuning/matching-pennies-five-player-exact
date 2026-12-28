import PetalStar
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {p : Bias} {t : Tab} {i j : Player} {S U T : Team} {b : Bool} {g : Kernel}
  {z h s : ℝ}

def bill (p : Bias) (i : Player) (b : Bool) (U : Team) (g : Kernel) :=
  avg p (fun y => g y*beam i b U y)

lemma bill_ok (p : Bias) (b : Bool) (hU : U ⊆ nbrs i)
    (hg : ∀ z, g z ∈ Set.Icc (0:ℝ) 1) :
    bill p i b U g ∈ Set.Icc (0:ℝ) (comparison p i b U) ∧ bill p i b U g ≤ avg p g := by
  rw [←beam_mass p b hU]
  exact ⟨⟨avg_nonneg (fun y => mul_nonneg (hg y).1 (beam_range _ _ _ _).1) _,
    avg_mono p (fun y => mul_le_of_le_one_left (beam_range _ _ _ _).1 (hg y).2)⟩,
    avg_mono p (fun y => mul_le_of_le_one_right (hg y).1 (beam_range _ _ _ _).2)⟩

lemma far (hU : U ⊆ nbrs i) (hT : T ⊆ nbrs i) (hd : Disjoint U T)
    (hg : ∀ z, g z ∈ Set.Icc (0:ℝ) 1) (p : Bias) (b : Bool) :
    bill p i b U g - comparison p i b U * (1-comparison p i (!b) T) ≤ bill p i (!b) T g := by
  rw [mul_sub,mul_one,←beam_mass p b hU,←beam_mass p (!b) hT,
    ←(beam_uses _ b U).indep (beam_uses _ (!b) T) (beams_disjoint hU hT hd),bill,bill,
    ←avg_sub,←avg_sub]
  apply avg_mono
  intro x
  have h1 := beam_range i b U x
  have h2 := beam_range i (!b) T x
  linarith only [mul_nonneg (mul_nonneg (hg x).1 (sub_nonneg.mpr h1.2)) h2.1,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (hg x).2) h1.1) (sub_nonneg.mpr h2.2)]

lemma local_fee (ht : Admissible t) (hi : i ∉ S) (hc : S.card=4) (hu : U ⊆ S)
    (hg : ∀ z, g z ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (he : bill p i b U g=comparison p i b U*(1-z^4)) (x : Roll) :
    bill p i b U g * whole S (weightRow p t i (!b) x)
      - avg p (fun y => g y * raw t (!b) S (swapIn i x y)) ≤
      ∑ k ∈ S, charge U (probRow p i b) z k *
        (removed S (weightRow p t i (!b) x) k-whole S (weightRow p t i (!b) x)) := by
  let T := requests t i (!b) S x
  have hT := (request_set t i (!b) S x).trans (neighbors hi)
  have hv := wt_ok p t i (!b) x
  have hf := row_ok p i b
  have hn := avg_nonneg (fun y => mul_nonneg (hg y).1 (raw_nn t (!b) S (swapIn i x y))) p
  rw [he]
  have hh := star_form ht hi x p (!b)
  by_cases hd : Disjoint U T
  · apply miss_fee hc hf hv hz hn
    rcases hh.2 with h0|h1
    · have h2 : whole S (weightRow p t i (!b) x)=0 := by
        rw [←hh.1,outsideMass];simp only [h0,avg_const]
      rw [h2]
      exact (mul_nonpos_of_nonneg_of_nonpos (whole_ok hf U).1
        (sub_nonpos.mpr (pow_nonneg hz.1 4))).trans hn
    · have h2 : whole S (weightRow p t i (!b) x)=comparison p i (!b) T := by
        rw [←hh.1,outsideMass,funext h1,beam_mass p (!b) hT]
      have h3 := far (hu.trans (neighbors hi)) hT hd hg p b
      rw [he] at h3
      simp only [h1,h2]
      change comparison p i b U*(comparison p i (!b) T-z^4) ≤ bill p i (!b) T g
      linarith only [h3]
  obtain ⟨k,hk,hk'⟩ := Finset.not_disjoint_iff.mp hd
  have h1 : weightRow p t i (!b) x k=1-probRow p i b k := by
    rw [request_wt hi hk' p,probRow,probRow,inv_prob]
  exact (sub_le_self _ hn).trans (meet_fee (hu hk) hk hf hv hz h1)

lemma avg_over (p : Bias) (f : Player → Kernel) (S : Team) :
    avg p (fun x => ∑ j ∈ S, f j x) = ∑ j ∈ S, avg p (f j) := by
  unfold avg
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem Data.bill_fee (H : Data p t i S b g s h) (hu : U ⊆ S)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (he : bill p i b U g=comparison p i b U*(1-z^4)) :
    bill p i b U g ≤ h + price s h*fee (comparison p i b U) z := by
  let B := avg p (raw t (!b) S)
  let v := fun x => weightRow p t i (!b) x
  let f := probRow p i b
  let a := charge U f z
  have hd := price_nn H.s_open H.h_unit
  have h0 (j : Player) (hj : j ∈ S) :
      avg p (fun x => a j*(removed S (v x) j-whole S (v x))) ≤ a j*(price s h * B) := by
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
  have h5 : bill p i b U g * B - h*B ≤ fee (comparison p i b U) z*(price s h*B) :=
    h2.trans (mul_le_mul_of_nonneg_right h4 (mul_nonneg hd H.pos.le))
  apply le_of_mul_le_mul_right _ H.pos
  unfold B at h5
  linarith only [h5]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
