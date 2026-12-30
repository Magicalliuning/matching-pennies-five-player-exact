import BundleLaw
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles
open BinaryReduction (I rect_mix)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {p : Bias ι} {f g : Kernel ι} {b c : ℝ}

lemma pos_part (h : 0<avg p f) :
    avg p (fun z => max (-f z) 0) < avg p (fun z => max (f z) 0) := by
  have he : avg p (fun z => max (f z) 0)-avg p (fun z => max (-f z) 0) = avg p f := by
    rw [←avg_sub]
    apply congrArg (avg p)
    funext x
    rcases le_total (f x) 0 with h1|h1
    · simp [max_eq_right h1,max_eq_left (neg_nonneg.mpr h1)]
    simp [max_eq_left h1,max_eq_right (neg_nonpos.mpr h1)]
  exact sub_pos.mp (he.symm ▸ h : 0<avg p (fun z => max (f z) 0)-avg p (fun z => max (-f z) 0))

lemma two_strict (hf : b<avg p f) (hg : c<avg p g) :
    ∃ (x y : Roll ι) (a : I), b<(a:ℝ)*f x+(1-(a:ℝ))*f y ∧
      c<(a:ℝ)*g x+(1-(a:ℝ))*g y := by
  let F (x : Roll ι) := f x-b
  let G (x : Roll ι) := g x-c
  have pF := pos_part (show 0<avg p F by
    unfold F
    rw [avg_sub,avg_const]
    exact sub_pos.mpr hf)
  have pG := pos_part (show 0<avg p G by
    unfold G
    rw [avg_sub,avg_const]
    exact sub_pos.mpr hg)
  have negF : 0≤avg p (fun x => max (-F x) 0) := avg_nonneg (fun _ => le_max_right _ _) _
  have negG : 0≤avg p (fun x => max (-G x) 0) := avg_nonneg (fun _ => le_max_right _ _) _
  have hex : ∃ x y, max (-F y) 0 * max (-G x) 0 < max (F x) 0 * max (G y) 0 := by
    by_contra! hn
    have bound (x : Roll ι) :
        max (F x) 0 * avg p (fun y => max (G y) 0) ≤ avg p (fun y => max (-F y) 0) * max (-G x) 0 := by
      rw [←avg_left,←avg_right]
      exact avg_mono p (hn x)
    have opp : avg p (fun x => max (F x) 0) * avg p (fun x => max (G x) 0) ≤
        avg p (fun x => max (-F x) 0) * avg p (fun x => max (-G x) 0) := by
      rw [←avg_right,←avg_left]
      exact avg_mono p bound
    exact (not_lt.mpr opp) ((mul_le_mul_of_nonneg_right pF.le negG).trans_lt
      (mul_lt_mul_of_pos_left pG (negF.trans_lt pF)))
  obtain ⟨x,y,hxy⟩ := hex
  obtain ⟨a,h1,h2⟩ := rect_mix hxy
  unfold F at h1
  unfold G at h2
  exact ⟨x,y,a,by linarith only [h1],by linarith only [h2]⟩

theorem two_patterns (p : Bias ι) (f g : Kernel ι) :
    ∃ (x y : Roll ι) (a : I), avg p f ≤ (a:ℝ)*f x+(1-(a:ℝ))*f y ∧
      avg p g ≤ (a:ℝ)*g x+(1-(a:ℝ))*g y := by
  let D := (Roll ι × Roll ι) × I
  let mix (F : Kernel ι) (z : D) := (z.2:ℝ)*F z.1.1+(1-(z.2:ℝ))*F z.1.2
  let R (z : D) := min (mix f z-avg p f) (mix g z-avg p g)
  have hm (F : Kernel ι) : Continuous (mix F) := by
    have hF : Continuous F := continuous_of_discreteTopology
    exact (continuous_subtype_val.comp continuous_snd).mul
      (hF.comp (continuous_fst.comp continuous_fst)) |>.add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
        (hF.comp (continuous_snd.comp continuous_fst)))
  have hr : Continuous R := ((hm f).sub continuous_const).min ((hm g).sub continuous_const)
  have hD : (Set.univ : Set D).Nonempty := ⟨((fun _ => true,fun _ => false),0),Set.mem_univ _⟩
  obtain ⟨z,_,hmax⟩ := isCompact_univ.exists_isMaxOn hD hr.continuousOn
  have hz : 0≤R z := by
    by_contra! hn
    obtain ⟨x,y,a,h1,h2⟩ := two_strict (p:=p) (f:=f) (g:=g)
      (b:=R z+avg p f) (c:=R z+avg p g) (by linarith) (by linarith)
    exact (hmax (Set.mem_univ (show D from ((x,y),a)))).not_gt
      (lt_min (lt_sub_iff_add_lt.mpr h1) (lt_sub_iff_add_lt.mpr h2))
  obtain ⟨h1,h2⟩ := le_min_iff.mp hz
  exact ⟨z.1.1,z.1.2,z.2,sub_nonneg.mp h1,sub_nonneg.mp h2⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles
