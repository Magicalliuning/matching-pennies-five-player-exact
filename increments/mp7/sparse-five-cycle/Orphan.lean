import SurvivorCover
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.StrictPair
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
open Information SignedPair
noncomputable section
variable {p u : Bias} {t g : Tab} {w : ℝ} {d e : Axis} {i : Player} {S : Team}

lemma orphan_factor (hi : IsolatedFrom u i S) (g : Tab) (b : Bool) :
    col u g (insert i S) b = avg u (person g b i)*col u g S b := by
  obtain ⟨z,hz,_⟩ := avg_pos (p:=u) (g:=fun _ => 1) (by rw [avg_one];exact zero_lt_one)
  have hu : Uses (ports u i)ᶜ (raw g b S) := by
    intro x y he
    apply raw_sees
    intro k hk d hkd
    exact he _ (Finset.mem_compl.mpr fun h =>
      Finset.disjoint_left.mp (hi.none d h) hkd hk)
  have he : avg u (person g b i)=avg u (track u g i b z) :=
    le_antisymm (avg_support_le fun _ hy => (track_good hz hy _ _ _).ge)
      (avg_support_le fun _ hy => (track_good hz hy _ _ _).le)
  change avg u (raw g b (insert i S))=_*avg u (raw g b S)
  rw [he,←(track_uses u g i b z).indep hu
    (Finset.disjoint_left.mpr fun _ h hh => Finset.mem_compl.mp hh h)]
  have hh (y : Roll) (hy : 0<mass u y) :
      raw g b (insert i S) y=track u g i b z y*raw g b S y := by
    rw [track_good hz hy,raw,Finset.prod_insert hi.1]
    rfl
  exact le_antisymm (avg_support_le fun _ hy => (hh _ hy).le)
    (avg_support_le fun _ hy => (hh _ hy).ge)

lemma four_bound (hS : S.card=4) (g : Tab) (u : Bias) :
    col u g S true*col u g S false≤1/16 := by
  have hh := mul_le_mul (group_first g u true S) (group_first g u false S)
    (sq_nonneg _) (Finset.prod_nonneg fun _ _ => avg_nonneg (fun _ => (face_range _ _).1) _)
  rw [←mul_pow,←Finset.prod_mul_distrib] at hh
  have hl (i : Player) (_ : i∈S) :
      avg u (person g true i)*avg u (person g false i)≤1/4 := by
    rw [show avg u (person g false i)=1-avg u (person g true i) from avg_compl _ _]
    linarith only [sq_nonneg (2*avg u (person g true i)-1)]
  have hu := hh.trans (Finset.prod_le_prod (fun _ _ =>
    mul_nonneg (avg_nonneg (fun _ => (face_range _ _).1) _)
      (avg_nonneg (fun _ => (face_range _ _).1) _)) hl)
  rw [Finset.prod_const,hS] at hu
  apply le_of_sq_le_sq _ (by norm_num)
  exact hu.trans (by norm_num)

theorem orphan (hi : IsolatedFrom u i S) (hS : S.card=4) (g : Tab) (a : I) :
    floorPay u g (insert i S) 1 a ≤ 1/16 := by
  let x := avg u (person g true i)
  have hx : x∈Set.Icc (0:ℝ) 1 := Soft.avg_unit u (fun z => face_range true (output g i z))
  have h1 : (a:ℝ)*(1-(a:ℝ))≤1/4 := by linarith only [sq_nonneg (2*(a:ℝ)-1)]
  have h2 : x*(1-x)≤1/4 := by linarith only [sq_nonneg (2*x-1)]
  have h3 := mul_le_mul h1 h2 (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (by norm_num)
  have hh := mul_le_mul h3 (four_bound hS g u)
    (mul_nonneg (col_nn _ _ _ _) (col_nn _ _ _ _)) (by norm_num)
  rw [floorPay,pow_one,pow_one,orphan_factor hi,orphan_factor hi,
    show avg u (person g false i)=1-x from avg_compl _ _]
  change min ((a:ℝ)*(x*_)) ((1-(a:ℝ))*((1-x)*_))≤_
  by_contra! hn
  have ha := lt_min_iff.mp hn
  linarith only [hh,mul_lt_mul ha.1 ha.2.le (by norm_num) (lt_trans (by norm_num : (0:ℝ)<1/16) ha.1).le]

theorem covers_or_low (d : Axis) (u : Bias) :
    Sparse.Covers (insert d (shared d u)) ∨
    ∀ (g : Tab) (a : I), floorPay u g d.valᶜ 1 a ≤ 1/16 := by
  by_cases h : Sparse.Covers (insert d (shared d u))
  · exact .inl h
  unfold Sparse.Covers at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  have h0 := Finset.mem_compl.mpr (hi d (Finset.mem_insert_self _ _))
  have hx : IsolatedFrom u i (d.valᶜ.erase i) := by
    refine ⟨Finset.notMem_erase _ _,fun j hj h => ?_⟩
    have hh := (Finset.mem_erase.mp hj).2
    have he : (spoke i j).val={i,j} := by simp [spoke,h.1]
    apply hi (spoke i j) _ (by simp [he])
    have hsub : (spoke i j).val ⊆ d.valᶜ := by
      rw [he]
      exact Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr hh)
    exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsub⟩,h.2⟩)
  right
  intro g a
  have hh := orphan hx (by rw [Finset.card_erase_of_mem h0,five d]) g a
  rwa [Finset.insert_erase h0] at hh

theorem strict_size (ht : Least p t (value 7) w)
    (hm : (shared d u).card+1<(live p).card) (g : Tab) (a : I) :
    floorPay u g d.valᶜ 1 a < value 7 := by
  rcases covers_or_low d u with hc|hl
  · apply strict_cover ht _ g a
    have hn : d∉shared d u := fun h => excludes d (Finset.mem_inter.mp h).1
    refine ⟨_,hc,?_,Finset.mem_insert_self _ _,fun e he hh =>
      Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨he,hh⟩)⟩
    rwa [Finset.card_insert_of_notMem hn]
  exact (hl g a).trans_lt (lt_trans (by norm_num [Vlo]) lower_numeric)

theorem strict_improved (ht : Least p t (value 7) w)
    (hm : (shared d u).card+1<(live p).card) (hg : Admissible g)
    (hx : 0<col u g d.valᶜ true) (hy : 0<col u g d.valᶜ false) :
    let P := post u g d.valᶜ true
    let Q := post u g d.valᶜ false
    ∀ r∈Set.Ioo (0:ℝ) 1,
      floorPay u g d.valᶜ 1 r * Real.exp (gain 1 (gap u P Q r) (contrast P Q)) < value 7 := by
  obtain ⟨q,s,_,he,hu⟩ := improve_table (by decide : 0<1) hg hx hy
  have hl := update_live (post_data hg hx).1 (post_data hg hy).1
    (post_data hg hx).2.1 (post_data hg hy).2.1 s he
  have he' : shared d q ⊆ shared d u := Finset.inter_subset_inter (Finset.Subset.refl _) hl
  exact fun r hr => (hu r hr).trans_lt (strict_size ht (lt_of_le_of_lt
    (Nat.add_le_add_right (Finset.card_le_card he') 1) hm) g s)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.StrictPair
