import SharpPoly

/-! A sharpened bound obtained by changing the product comparison law
at a single player, and keeping a joint endpoint estimate on the path. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
open MeasureTheory Wedge
noncomputable section
namespace Wedge.Signal
variable (s j : Signal)

lemma yes_dir (hs : s.Direction) (hj : j.Direction) : 0 < s.yes j :=
  mul_pos (pow_pos (j.open_dir hj).1 _) (lt_min (s.dir_umean hs).1
    (mul_pos (s.dir_umean hs).2.2 (j.w_dir_pos hj)))

lemma skip_dir (hs : s.Direction) (hj : j.Direction) : 0 < s.skip j :=
  mul_pos (s.dir_umean hs).2.2 (j.dir_umean hj).1

lemma edge_dir (hs : s.Direction) (hj : j.Direction) {m : ℝ}
    (hm : m ∈ Set.Icc (0:ℝ) 1) :
    64*(m*s.yes j)*(m*s.rev.yes j.rev+(1-m)*s.rev.skip j.rev) ≤ 9/16 := by
  have h1 : 64*s.yes j*s.rev.yes j.rev ≤ 16*s.g2*j.p^2*(1-j.p)^2 := by
    have he : s.yes j ≤ j.p^2*s.U := mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
    have he' : s.rev.yes j.rev ≤ (1-j.p)^2*s.rev.U :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
    have h := mul_le_mul he he' (s.rev.yes_dir j.rev (s.direction_rev hs) (j.direction_rev hj)).le
      (mul_nonneg (sq_nonneg _) s.U_nn)
    unfold g2
    linarith only [h]
  have h2 : 64*s.yes j*s.rev.skip j.rev ≤ 16*s.l2*j.p^2*(1-j.p*(2-j.p)*(1-j.c))*(1-j.c) := by
    have ht : s.yes j ≤ j.p^2*(s.op*(1-j.c)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
    have hb := mul_le_mul ht j.rev_limit j.rev.U_nn
      (mul_nonneg (sq_nonneg _) (mul_nonneg s.op_nn (j.w_dir_pos hj).le))
    unfold l2 skip
    linarith only [mul_le_mul_of_nonneg_right hb s.rev.op_nn]
  let A := 16*j.p^2*(1-j.p)^2*m^2
  let B := 16*j.p^2*(1-j.p*(2-j.p)*(1-j.c))*(1-j.c)*m*(1-m)
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by
    have h0 := j.rev.U_nn.trans j.rev_limit
    have hu := j.w_dir_pos hj
    have hq := hm.1
    have ht := sub_nonneg.mpr hm.2
    unfold B
    positivity
  have h3 := Sharp.mix_hull ha hb (s.dir_g hs) s.op_product (s.end_convex hs)
    (fun k => by
      unfold A B
      linarith only [Sharp.mix_edge k (j.open_dir hj) (j.w_dir hj) hm])
  unfold A B at h3
  unfold l2 at h2
  linarith only [h3,mul_le_mul_of_nonneg_right h1 (sq_nonneg m),
    mul_le_mul_of_nonneg_right h2 (mul_nonneg hm.1 (sub_nonneg.mpr hm.2))]

theorem path75 (hs : s.Direction) (hj : j.Direction) (k : Signal) :
    64*(k.m*s.yes j+k.a*s.skip j)*(k.m*s.rev.yes j.rev+k.c*s.rev.skip j.rev) ≤ 9/16 := by
  apply mix_both (s.yes_dir j hs hj) (s.rev.yes_dir j.rev (s.direction_rev hs) (j.direction_rev hj))
    (s.skip_dir j hs hj) (s.rev.skip_dir j.rev (s.direction_rev hs) (j.direction_rev hj))
    k.hm k.ha k.hc (by linarith only [k.sum])
  · have he := mul_le_mul s.op_product (j.dir_g hj)
      (show 0 ≤ j.g2 from mul_nonneg (mul_nonneg (by norm_num) j.U_nn) j.rev.U_nn)
      zero_le_one
    unfold g2 at he
    unfold skip
    linarith only [he]
  · exact fun m hm => s.edge_dir j hs hj hm
  · intro m hm
    have he := s.rev.edge_dir j.rev (s.direction_rev hs) (j.direction_rev hj) hm
    rwa [s.invol,j.invol] at he

end Wedge.Signal

variable {p : Bias} {t : Tab} {i j : Player}

lemma direction (ht : Admissible t)
    (h : Tilt.C < cylinder t p i true {j}*cylinder t p i false {j}) :
    (sig p ht i (spoke i j) true).Direction := by
  rw [single_cylinder,single_cylinder] at h
  simp only [Signal.Direction,sig,prob,Tilt.C,Bool.not_true,Bool.not_false,Bool.false_eq_true,
    ↓reduceIte] at h ⊢
  linarith only [h]

theorem Triangle.wedge75 (r : Triangle) (ht : Admissible t) (p : Bias)
    (hs : (sig p ht r.i r.e true).Direction) (hj : (sig p ht r.j r.f true).Direction) :
    64 * lossSq t p r.team ≤ 9/16 := by
  have hp := r.row_limit ht p true (Signal.dir_umean _ hs).2.1
  have hs' : (sig p ht r.i r.e (!true)).Direction := by
    rw [sig_rev]
    exact Signal.direction_rev _ hs
  have hq := r.row_limit ht p (!true) (Signal.dir_umean _ hs').2.1
  rw [sig_rev,sig_rev,sig_rev] at hq
  change colSq t p r.team false ≤ _ at hq
  have h := mul_le_mul hp hq (ms_nn _ _) ((ms_nn _ _).trans hp)
  unfold lossSq
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 64)).trans
  rw [← mul_assoc]
  exact Signal.path75 _ _ hs hj (sig p ht r.k r.f true)

theorem square75 (ht : Admissible t) (p : Bias) : (productScore p t)^2 ≤ 9/16 := by
  by_contra! h
  choose f hf hg using Tilt.forced_pair ht h
  have hh (i : Player) : i ≠ f i := (Finset.mem_erase.mp (hf i)).1.symm
  obtain ⟨i,hi⟩ := odd_path f hh
  let r : Triangle := ⟨i,f i,f (f i),hh i,hh (f i),hi⟩
  have hu := r.wedge75 ht p (direction ht (hg i)) (direction ht (hg (f i)))
  have he := score_group t p r.team
  have hc : r.team.card = 3 := by
    simp [Triangle.team,r.ij,r.jk,r.ki.symm]
  rw [hc] at he
  linarith only [h,hu,he]

theorem product75 (ht : Admissible t) (p : Bias) :
    128 * (headPoly p t * tailPoly p t) ≤ 3/4 := by
  apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 3/4)
  simpa only [show (3/4:ℝ)^2=9/16 by norm_num,productScore] using square75 ht p

theorem measurable_75 (f : Profile 7) (hf : ∀ i, Measurable (f i)) :
    128 * (probAllHeads f * probAllTails f) ≤ 3/4 := by
  obtain ⟨p,t,ht,h1,h2⟩ := Pareto.dominate (by decide : 2 ≤ 7) f hf
  have hx : 0 ≤ probAllHeads f := integral_nonneg
    (fun u => Finset.prod_nonneg (fun i _ => (f i (fun d => u d.1)).property.1))
  have hy : 0 ≤ probAllTails f := integral_nonneg
    (fun u => Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (f i (fun d => u d.1)).property.2))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 hy (hx.trans h1))
    (by norm_num : (0:ℝ) ≤ 128)).trans (product75 ht p)

theorem value_sq_75 : 512 * value 7 ^ 2 ≤ 3 := by
  obtain ⟨p,t,w,h⟩ := least_exists
  have he := product75 h.admissible p
  rw [h.balancedH,h.balancedT] at he
  linarith only [he]

theorem interval75 :
    69549009835414900077725332562511 / (10:ℝ)^33 < value 7 ∧
    value 7 < 76546554461974316 / (10:ℝ)^18 := by
  refine ⟨lower_numeric,?_⟩
  by_contra! hn
  have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 76546554461974316/10^18 by norm_num) hn 2
  linarith only [h,value_sq_75]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
