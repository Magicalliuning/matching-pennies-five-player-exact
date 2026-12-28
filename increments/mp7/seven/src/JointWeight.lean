import JoinedEvents
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Combined
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool} {S : Team}
  {F G L R : Kernel} {d e m n D K A X Y B q h k l c a u v : ℝ}

def rebate (a : ℝ) := a*(2-a)
def untaxed (a : ℝ) (F L : Kernel) : Kernel :=
  fun z => 1-a*L z+2/5*(1-F z)

def Balances (a u c : ℝ) :=
  a∈Set.Icc (0:ℝ) 1 ∧ u∈Set.Icc (0:ℝ) 1 ∧ c∈Set.Icc (0:ℝ) 1 ∧ c^2≤rebate a*rebate u

lemma rebate_nn (ha : a∈Set.Icc (0:ℝ) 1) : 0≤rebate a :=
  mul_nonneg ha.1 (by linarith only [ha.2])

lemma untaxed_norm (_ha : a∈Set.Icc (0:ℝ) 1) (hf : ∀ z, F z=0 ∨ F z=1)
    (hl : ∀ z, L z=0 ∨ L z=1) (ho : ∀ z, L z≤F z) (p : Bias) :
    ms p (untaxed a F L) ≤ 2-avg p F-rebate a*avg p L := by
  rw [←avg_left,←avg_const p 2,←avg_sub,←avg_sub]
  unfold ms
  apply avg_mono
  intro z
  have he := ho z
  unfold untaxed rebate
  rcases hf z with h|h <;> rcases hl z with g|g <;> rw [h,g] at he ⊢ <;> linarith

lemma mix_geometric (hm : 0≤m) (hn : 0≤n) (hu : d^2≤m*n) :
    2*d ≤ m+n :=
  le_of_sq_le_sq (by linarith only [hu,sq_nonneg (m-n)]) (add_nonneg hm hn)

lemma amt_nn (p : Bias) (F : Kernel) : 0≤ms p F := avg_nonneg (fun z => sq_nonneg (F z)) p

lemma square_use {C : Batch} (hf : Uses C F) (hl : Uses C L) (a : ℝ) :
    Uses C (fun z => (untaxed a F L z)^2) := by
  intro z y he
  dsimp only [untaxed]
  rw [hl _ _ he,hf _ _ he]

lemma pair_bound (p : Bias) (ha : Balances a u c)
    (hf : ∀ z, F z=0 ∨ F z=1) (hg : ∀ z, G z=0 ∨ G z=1)
    (hl : ∀ z, L z=0 ∨ L z=1) (hr : ∀ z, R z=0 ∨ R z=1)
    (hlf : ∀ z, L z≤F z) (hrg : ∀ z, R z≤G z)
    (hd : d^2=avg p L*avg p R) (he : e^2=avg p F*avg p G) :
    0≤2-e-c*d ∧ ms p (untaxed a F L)*ms p (untaxed u G R)≤(2-e-c*d)^2 := by
  have hF := untaxed_norm ha.1 hf hl hlf p
  have hG := untaxed_norm ha.2.1 hg hr hrg p
  have hL := (Soft.avg_unit p (binary_unit hl)).1
  have hR := (Soft.avg_unit p (binary_unit hr)).1
  have hmid : (c*d)^2 ≤ (rebate a*avg p L)*(rebate u*avg p R) := by
    rw [mul_pow,hd,mul_mul_mul_comm (rebate a)]
    exact mul_le_mul_of_nonneg_right ha.2.2.2 (mul_nonneg hL hR)
  have hd' := mix_geometric (mul_nonneg (rebate_nn ha.1) hL)
    (mul_nonneg (rebate_nn ha.2.1) hR) hmid
  have he' := mix_geometric (Soft.avg_unit p (binary_unit hf)).1
    (Soft.avg_unit p (binary_unit hg)).1 he.le
  have hh : (ms p (untaxed a F L)+ms p (untaxed u G R))/2≤2-e-c*d := by
    linarith only [hF,hG,hd',he']
  have hn := div_nonneg (add_nonneg (amt_nn p (untaxed a F L))
    (amt_nn p (untaxed u G R))) (by norm_num : (0:ℝ)≤2)
  exact ⟨hn.trans hh,first_pairs.trans (pow_le_pow_left₀ hn hh 2)⟩

lemma negative_bound (p : Bias) {E H : Batch} (hh : Disjoint E H)
    (hf : Uses E F) (hl : Uses E L) (hg : Uses H G) (hr : Uses H R)
    (ha : ms p (untaxed a F L)*ms p (untaxed u G R)≤K^2) :
    Envelope p (pair (untaxed a F L) (untaxed u G R)) (K^2) := by
  have h0 := (square_use hf hl a).indep (square_use hg hr u) hh p
  have h1 : ms p (pair (untaxed a F L) (untaxed u G R)) ≤ K^2 := by
    unfold ms pair
    simp only [mul_pow]
    exact h0.trans_le ha
  intro Y hy
  have he : ms p Y≤avg p Y := avg_mono p fun z => pow_le_of_le_one (hy z).1 (hy z).2 (by decide)
  rw [mul_comm]
  exact (Porch.pair_sq _ _ _).trans
    (mul_le_mul h1 he (amt_nn _ _) (sq_nonneg _))


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Combined
