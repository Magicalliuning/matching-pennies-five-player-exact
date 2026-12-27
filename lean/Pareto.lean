import Rigidity

/-! Exact simultaneous domination for both columns, including the boundary. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction.Pareto

open MeasureTheory
variable {n : ℕ}

lemma two_levels {f g : I → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    {b c : ℝ} (h₁ : b < ∫ x, f x) (h₂ : c < ∫ x, g x) :
    ∃ x y p : I, y ≤ x ∧ b < (p : ℝ) * f x + (1-(p : ℝ)) * f y ∧
                 c < (p : ℝ) * g x + (1-(p : ℝ)) * g y := by
  have hF := hf.sub (integrable_const b)
  have hG := hg.sub (integrable_const c)
  have he : 0 < ∫ x, (f x - b) := by
    rw [integral_sub hf (integrable_const b),integral_const,probReal_univ,one_smul]
    exact sub_pos.mpr h₁
  have he' : 0 < ∫ x, (g x - c) := by
    rw [integral_sub hg (integrable_const c),integral_const,probReal_univ,one_smul]
    exact sub_pos.mpr h₂
  obtain ⟨x,y,p,ho,hx,hy⟩ := ordered_atoms hF hG he he'
  change 0 < (p:ℝ)*(f x-b)+(1-(p:ℝ))*(f y-b) at hx
  change 0 < (p:ℝ)*(g x-c)+(1-(p:ℝ))*(g y-c) at hy
  exact ⟨x,y,p,ho,by linarith only [hx],by linarith only [hy]⟩

theorem compress_both (S : Finset (Die n)) {f g : Ω n → ℝ} {b c : ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (rf : ∀ u, f u ∈ Set.Icc (0:ℝ) 1) (rg : ∀ u, g u ∈ Set.Icc (0:ℝ) 1)
    (h₁ : b < ∫ u, f u ∂diceLaw n) (h₂ : c < ∫ u, g u ∂diceLaw n) :
    ∃ a : Change n, (∀ d, Measurable (a d)) ∧
      (∀ d ∈ S, ∃ p x y, y ≤ x ∧ a d = choose p x y) ∧
      (∀ d ∉ S, a d = id) ∧
      (b < ∫ u, f (reindex a u) ∂diceLaw n) ∧
      (c < ∫ u, g (reindex a u) ∂diceLaw n) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => id,fun _ => measurable_id,by simp,fun _ _ => rfl,h₁,h₂⟩
  | @insert d S hd ih =>
    obtain ⟨a,ha,hs,hid,hf',hg'⟩ := ih
    have mf := hf.comp (reindex_meas ha)
    have mg := hg.comp (reindex_meas ha)
    have sf := slice_mean d mf (fun _ => rf _)
    have sg := slice_mean d mg (fun _ => rg _)
    obtain ⟨x,y,p,hord,hx,hy⟩ := two_levels
      (slice_int d mf (fun _ => rf _)) (slice_int d mg (fun _ => rg _))
      (hf'.trans_eq sf) (hg'.trans_eq sg)
    refine ⟨Function.update a d (choose p (a d x) (a d y)),?_,?_,?_,?_,?_⟩
    · intro e
      by_cases he : e = d
      · subst e
        rw [Function.update_self]
        exact choose_meas _ _ _
      · rw [Function.update_of_ne he]
        exact ha e
    · intro e he
      rcases Finset.mem_insert.mp he with heq|hh
      · subst e
        refine ⟨p,a d x,a d y,?_,Function.update_self ..⟩
        rw [hid d hd]
        exact hord
      · have hne : e ≠ d := by rintro rfl; exact hd hh
        rw [Function.update_of_ne hne]
        exact hs e hh
    · intro e he
      rw [Finset.mem_insert,not_or] at he
      rw [Function.update_of_ne he.1]
      exact hid e he.2
    · rw [reindex_step]
      exact hx.trans_eq (slice_choose d mf (fun _ => rf _) p x y).symm
    · rw [reindex_step]
      exact hy.trans_eq (slice_choose d mg (fun _ => rg _) p x y).symm


theorem pure_both {b c : ℝ} (hn : 2 ≤ n) (f : Profile n)
    (hf : ∀ i, Measurable (f i)) (hh0 : b < probAllHeads f) (ht : c < probAllTails f) :
    ∃ (p : Die n → I) (t : Table n), Admissible t ∧ b < headPoly p t ∧ c < tailPoly p t := by
  let q : Global n := fun i u => f i (fun d => u d.1)
  have hq (i) : Measurable (q i) :=
    (hf i).comp (measurable_pi_lambda _ fun d => measurable_pi_apply d.val)
  have hv : Visible q := by
    intro i u v huv
    have e : (fun d : SeenDie n i => u d.val) = (fun d => v d.val) :=
      funext fun d => huv d.val d.property
    exact congrArg (f i) e
  obtain ⟨r,hr,vr,ir,pr,gain⟩ := sort_all Finset.univ q hq hv
  have hH : b < eventValue true r := hh0.trans_le (gain true)
  have hT : c < eventValue false r := ht.trans_le (gain false)
  obtain ⟨a,_,hs,_,hH',hT'⟩ := compress_both Finset.univ
    (f := fun u => ∏ i, face true (r i u)) (g := fun u => ∏ i, face false (r i u))
    (Finset.measurable_prod _ fun i _ => (face_meas true).comp (hr i))
    (Finset.measurable_prod _ fun i _ => (face_meas false).comp (hr i))
    (fun u => unit_prod fun i => face_range true (r i u))
    (fun u => unit_prod fun i => face_range false (r i u)) hH hT
  choose p x y hxy hh using fun d => hs d (Finset.mem_univ d)
  let t : Table n := fun i z => r i (fill i x y z)
  have had : Admissible t :=
    ⟨fun i _ _ hz => ir i _ _ (fill_mono i hxy hz) (by simp),
      fun i _ => pure_all hn pr i _⟩
  have eq (i) (u : Ω n) :
      bprofile p t i (fun d => u d.1) = r i (reindex a u) := by
    apply vr
    intro d hd
    by_cases he : u d ≤ p d <;> simp [fill,hd,reindex,hh,choose,he]
  refine ⟨p,t,had,?_⟩
  rw [← head_eq,← tail_eq]
  unfold probAllHeads probAllTails
  simp only [eq]
  exact ⟨hH',hT'⟩


lemma both_cont :
    Continuous (fun z : Param n => headPoly z.1 z.2) ∧
    Continuous (fun z : Param n => tailPoly z.1 z.2) := by
  unfold headPoly tailPoly
  constructor
  · refine continuous_finsetSum _ fun z _ => (mass_cont z).mul ?_
    exact continuous_finsetProd _ fun i _ => response_cont i z
  · refine continuous_finsetSum _ fun z _ => (mass_cont z).mul ?_
    exact continuous_finsetProd _ fun i _ => continuous_const.sub (response_cont i z)

lemma adm_nonempty (n : ℕ) : {z : Param n | Admissible z.2}.Nonempty := by
  refine ⟨(fun _ => 0,fun _ _ => 0),?_,?_⟩
  · exact fun _ _ _ _ => le_rfl
  · exact fun _ _ => Or.inl rfl

theorem dominate (hn : 2 ≤ n) (f : Profile n) (hf : ∀ i, Measurable (f i)) :
    ∃ (p : Die n → I) (t : Table n), Admissible t ∧
      probAllHeads f ≤ headPoly p t ∧ probAllTails f ≤ tailPoly p t := by
  let margin := fun z : Param n => min (headPoly z.1 z.2 - probAllHeads f)
    (tailPoly z.1 z.2 - probAllTails f)
  have hcont : Continuous margin :=
    ((both_cont (n:=n)).1.sub continuous_const).min
      ((both_cont (n:=n)).2.sub continuous_const)
  obtain ⟨x,hx,ht⟩ := (admissible_closed n).isCompact.exists_isMaxOn
    (adm_nonempty n) hcont.continuousOn
  have hnonneg : 0 ≤ margin x := by
    by_contra! h
    obtain ⟨q,u,hu,h1,h2⟩ := pure_both (b:=margin x+probAllHeads f)
      (c:=margin x+probAllTails f) hn f hf (by linarith) (by linarith)
    have hm : margin (q,u) ≤ margin x := ht (show (q,u) ∈ {z : Param n | Admissible z.2} from hu)
    exact (not_lt.mpr hm) (lt_min_iff.mpr ⟨lt_sub_iff_add_lt.mpr h1,lt_sub_iff_add_lt.mpr h2⟩)
  obtain ⟨h1,h2⟩ := le_min_iff.mp hnonneg
  exact ⟨x.1,x.2,hx,sub_nonneg.mp h1,sub_nonneg.mp h2⟩

def columns (n : ℕ) : Set (ℝ × ℝ) :=
  {r | ∃ f : Profile n, (∀ i, Measurable (f i)) ∧ r = (probAllHeads f,probAllTails f)}

theorem monotone_objective (hn : 2 ≤ n) (F : ℝ × ℝ → ℝ)
    (hc : Continuous F) (hm : Monotone F) :
    ∃ (p : Die n → I) (t : Table n), Admissible t ∧
      IsGreatest (F '' columns n) (F (headPoly p t,tailPoly p t)) := by
  let result := fun z : Param n => (headPoly z.1 z.2,tailPoly z.1 z.2)
  have hr : Continuous result :=
    (both_cont (n:=n)).1.prodMk (both_cont (n:=n)).2
  obtain ⟨x,hx,ht⟩ := (admissible_closed n).isCompact.exists_isMaxOn
    (adm_nonempty n) (hc.comp hr).continuousOn
  refine ⟨x.1,x.2,hx,⟨result x,?_,rfl⟩,?_⟩
  · exact ⟨bprofile x.1 x.2,bprofile_meas _ _,by rw [head_eq,tail_eq]⟩
  · rintro _ ⟨r,⟨f,hf,rfl⟩,rfl⟩
    obtain ⟨p,t,ha,hH,hT⟩ := dominate hn f hf
    have hle : (probAllHeads f,probAllTails f) ≤ result (p,t) := ⟨hH,hT⟩
    exact (hm hle).trans (ht (show (p,t) ∈ {z : Param n | Admissible z.2} from ha))

#print axioms dominate
#print axioms monotone_objective

end OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction.Pareto
