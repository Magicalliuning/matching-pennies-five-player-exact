import CoreAverage

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t : Tab} {s : Split} {G : Team} {r : Triangle}

lemma PairOK.product (h : PairOK t p true G) :
    mp t p true G * mp t p false G ≤ 1/64 := by
  let x := cr (mp t p true G)
  let y := cr (mp t p false G)
  have hx : 0 ≤ x := cr_nonneg (mp_nonneg _ _ _ _)
  have hy : 0 ≤ y := cr_nonneg (mp_nonneg _ _ _ _)
  change x+y ≤ 1 at h
  have h1 : x*y ≤ 1/4 := by
    linarith only [pow_le_pow_left₀ (add_nonneg hx hy) h 2,sq_nonneg (x-y)]
  have hu := pow_le_pow_left₀ (mul_nonneg hx hy) h1 3
  unfold x y at hu
  rw [mul_pow,cr_cube (mp_nonneg _ _ _ _),cr_cube (mp_nonneg _ _ _ _)] at hu
  exact hu.trans (by norm_num)

lemma mt_cauchy (t : Tab) (p : Bias) (G : Team) (b : Bool) :
    mt t p b G ^ 2 ≤ avg p (block t p b G) * colSq t p G b := by
  let f := block t p b G
  have hr : ReadTwo f (fun z => Real.sqrt (f z)) (fun _ => 1) :=
    fun _ => .inr (.inr (fun _ _ _ => rfl))
  have he (z : Roll) : Real.sqrt (f z) ^ 2 = f z :=
    Real.sq_sqrt (block_range _ _ _ _ _).1
  have hh := triple_sq hr p
  simp only [ms,mul_one,he,one_pow,avg_one] at hh
  rw [mul_comm]
  exact hh

lemma mt_two (t : Tab) (p : Bias) (G : Team) :
    mt t p true G ^ 2 * mt t p false G ^ 2 ≤
      avg p (block t p true G) * avg p (block t p false G) * lossSq t p G := by
  have hh := mt_cauchy t p G true
  have ht := mt_cauchy t p G false
  exact (mul_le_mul hh ht (sq_nonneg _) ((sq_nonneg _).trans hh)).trans_eq
    (mul_mul_mul_comm _ _ _ _)

theorem pair_split (h2 : PairOK t p true s.second) (h3 : PairOK t p true s.third) :
    productScore p t ^ 3 ≤ 512*(mt t p true s.first ^ 2 * mt t p false s.first ^ 2) := by
  have hp := mul_le_mul_of_nonneg_right h2.product
    (mul_nonneg (mp_nonneg t p true s.third) (mp_nonneg t p false s.third))
  have he := hp.trans (mul_le_mul_of_nonneg_left h3.product (by norm_num))
  have ht := mul_le_mul_of_nonneg_left he
    (mul_nonneg (sq_nonneg (mt t p true s.first)) (sq_nonneg (mt t p false s.first)))
  have h1 := split_cubic t p true s
  have h0 := split_cubic t p false s
  have hh := mul_le_mul h1 h0 (pow_nonneg (win_nonneg _ _ _) _)
    ((pow_nonneg (win_nonneg _ _ _) _).trans h1)
  change (128*(winMass t true p*winMass t false p))^3 ≤ _
  linarith only [hh,ht]

theorem Rising.core_large (h : Rising p t) (ht : Admissible t)
    (h2 : Duo p t s.second) (h3 : Duo p t s.third) (hs : s.first=r.team) :
    601/1000 < 64 * lossSq t p r.team := by
  have hh := pair_split (s:=s) (h2.third ht true) (h3.third ht true)
  rw [hs] at hh
  have h0 := mul_le_mul_of_nonneg_right (r.first_cap ht p) (loss_nn t p r.team)
  have hu := pow_lt_pow_left₀ (show 1439/2000 < productScore p t from h)
    (by norm_num) (by decide : 3 ≠ 0)
  linarith only [hh,h0,hu,mt_two t p r.team]

def Breaks (t : Tab) (p : Bias) (r : Triangle) : Prop :=
  Lead p t r.i r.j ∧ (Lead p t r.j r.k ∨ Lead p t r.k r.j) ∧
    601/1000 < 64*lossSq t p r.team

theorem Rising.breaks (h : Rising p t) (ht : Admissible t) : ∃ r : Triangle, Breaks t p r := by
  obtain ⟨s,⟨r,hf,h1,h2⟩,hg,hl⟩ := h.two ht
  exact ⟨r,h1,h2,h.core_large ht hg hl hf⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
