import PoolMerge
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Extra
noncomputable section

variable {p : Bias} {F G : Kernel} {a b v x y : ℝ}

def balance (p : Bias) (F G : Kernel) (z : Gate × I) :=
  min ((z.2:ℝ)*good p F z.1) ((1-(z.2:ℝ))*bad p G z.1)

lemma balance_cont (p : Bias) (F G : Kernel) : Continuous (balance p F G) := by
  have hr : Continuous (fun x : Gate × I => (x.2:ℝ)) := continuous_subtype_val.comp continuous_snd
  have hc (z : Roll) : Continuous (fun x : Gate × I => (x.1 z:ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply z).comp continuous_fst)
  refine (hr.mul ?_).min ((continuous_const.sub hr).mul ?_)
  · unfold good avg
    exact continuous_finsetSum _ fun z _ => continuous_const.mul ((hc z).mul continuous_const)
  · unfold bad avg
    exact continuous_finsetSum _ fun z _ =>
      continuous_const.mul ((continuous_const.sub (hc z)).mul continuous_const)

def blend (f g : Gate) (s : I) : Gate := fun x =>
  ⟨linear (f x) (g x) s,by
    have h1 := (f x).property
    have h2 := (g x).property
    have h3 := s.property
    unfold linear
    exact ⟨add_nonneg (mul_nonneg h3.1 h1.1) (mul_nonneg (sub_nonneg.mpr h3.2) h2.1),
      by linarith only [mul_le_of_le_one_right h3.1 h1.2,
        mul_le_of_le_one_right (sub_nonneg.mpr h3.2) h2.2]⟩⟩

lemma blend_good (p : Bias) (F : Kernel) (f g : Gate) (s : I) :
    good p F (blend f g s)=linear (good p F f) (good p F g) s := by
  unfold good blend linear
  simp only [add_mul,mul_assoc,avg_law]

lemma blend_bad (p : Bias) (F : Kernel) (f g : Gate) (s : I) :
    bad p F (blend f g s)=linear (bad p F f) (bad p F g) s := by
  unfold bad linear
  rw [←avg_law]
  apply congrArg (avg p)
  funext z
  change (1-linear (f z) (g z) s)*F z=_
  unfold linear
  ring

lemma harm_max (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ s : I, min ((s:ℝ)*a) ((1-(s:ℝ))*b) ≤ v) :
    a*b ≤ v*(a+b) := by
  rcases (add_nonneg ha hb).eq_or_lt with e|e
  · rw [←e,mul_zero,show a=0 by linarith,zero_mul]
  let r : I := ⟨b/(a+b),div_nonneg hb e.le,(div_le_one e).mpr (by linarith)⟩
  have he : (1-(r:ℝ))*b=(r:ℝ)*a := by
    change (1-b/(a+b))*b=b/(a+b)*a
    field_simp
    ring
  have hh := h r
  rw [he,min_self] at hh
  change b/(a+b)*a ≤ v at hh
  rwa [div_mul_eq_mul_div,mul_comm b,div_le_iff₀ e] at hh

lemma harm_below (ha : 0 ≤ a) (hb : 0 ≤ b) {r : ℝ} :
    min (r*a) ((1-r)*b) * (a+b) ≤ a*b := by
  have h1 := mul_le_mul_of_nonneg_right (min_le_left (r*a) ((1-r)*b)) hb
  have h2 := mul_le_mul_of_nonneg_right (min_le_right (r*a) ((1-r)*b)) ha
  linarith only [h1,h2]

lemma harm_tangent (he : a*b=v*(a+b)) (h0 : 0 < a+b)
    (hh : ∀ s : I, linear x a s*linear y b s ≤ v*(linear x a s+linear y b s)) :
    (b/(a+b))^2*x+(1-b/(a+b))^2*y ≤ v := by
  have hk : b*(x-a)+a*(y-b) ≤ v*((x-a)+(y-b)) := by
    by_contra! h
    obtain ⟨s,hs,hp,_⟩ := common_step (sub_pos.mpr h) (by norm_num : (0:ℝ)<1)
      ((x-a)*(y-b)) 0
    have hv := hh s
    unfold linear at hv
    linarith only [he,hv,mul_pos hs hp]
  rw [show 1-b/(a+b)=a/(a+b) by field_simp;ring]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hk h0.le,congrArg (fun t => t*x) he,
    congrArg (fun t => t*y) he,congrArg (fun t => t*(a+b)) he]

lemma to_score (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v) (h : a*b ≤ v*(a+b)) (r : ℝ) :
    min (r*a) ((1-r)*b) ≤ v := by
  rcases (add_nonneg ha hb).eq_or_lt with e|e
  · rw [show a=0 by linarith,show b=0 by linarith,mul_zero,mul_zero,min_self]
    exact hv
  exact le_of_mul_le_mul_right ((harm_below ha hb).trans h) e

theorem price_weight (hf : ∀ x, 0≤F x) (hg : ∀ x, 0≤G x)
    (hv : 0 ≤ v)
    (h : ∀ f, good p F f*bad p G f ≤ v*(good p F f+bad p G f)) :
    ∃ r ∈ Set.Icc (0:ℝ) 1, ∀ f,
      r^2*good p F f+(1-r)^2*bad p G f ≤ v := by
  have haa (f : Gate) : 0 ≤ good p F f :=
    avg_nonneg (fun z => mul_nonneg (f z).property.1 (hf z)) _
  have hbb (f : Gate) : 0 ≤ bad p G f :=
    avg_nonneg (fun z => mul_nonneg (sub_nonneg.mpr (f z).property.2) (hg z)) _
  by_cases hF : avg p F ≤ 0
  · refine ⟨1,⟨zero_le_one,le_rfl⟩,fun f => ?_⟩
    have ha : good p F f ≤ avg p F :=
      avg_mono p (fun z => mul_le_of_le_one_left (hf z) (f z).property.2)
    simpa using ha.trans (hF.trans hv)
  by_cases hG : avg p G ≤ 0
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,fun f => ?_⟩
    have hb : bad p G f ≤ avg p G :=
      avg_mono p (fun z => mul_le_of_le_one_left (hg z) (sub_le_self _ (f z).property.1))
    simpa using hb.trans (hG.trans hv)
  let u : I := ⟨1/2,by norm_num,by norm_num⟩
  let e : Gate × I := (fun _ => u,u)
  have hp : 0 < balance p F G e := by
    have hu : (1:ℝ)-1/2=1/2 := by norm_num
    change 0 < min ((1/2)*avg p (fun z => (1/2)*F z))
      ((1-1/2)*avg p (fun z => (1-1/2)*G z))
    simp only [hu,avg_left,lt_min_iff]
    have hf' := not_le.mp hF
    have hg' := not_le.mp hG
    constructor <;> positivity
  obtain ⟨⟨f,t⟩,_,ht⟩ := isCompact_univ.exists_isMaxOn
    (show (Set.univ : Set (Gate × I)).Nonempty from ⟨e,Set.mem_univ _⟩)
    (balance_cont p F G).continuousOn
  let v₀ := balance p F G (f,t)
  let a := good p F f
  let b := bad p G f
  have hmax (z : Gate × I) : balance p F G z ≤ v₀ := ht (Set.mem_univ z)
  have hs : 0 < v₀ := hp.trans_le (hmax e)
  have h0 : 0 < a+b := by
    by_contra! hn
    have ha : 0≤a := haa f
    have hb : 0≤b := hbb f
    have h1 : v₀ ≤ t.val*a := min_le_left _ _
    rw [show a=0 by linarith,mul_zero] at h1
    exact hs.not_ge h1
  have hle : v₀ ≤ v := to_score (haa f) (hbb f) hv (h f) _
  have harm (g : Gate) : good p F g*bad p G g ≤ v₀*(good p F g+bad p G g) :=
    harm_max (haa g) (hbb g) (fun r => hmax (g,r))
  have he : a*b=v₀*(a+b) := le_antisymm (harm f) (harm_below (haa f) (hbb f))
  refine ⟨b/(a+b),⟨div_nonneg (hbb f) h0.le,(div_le_one h0).mpr (le_add_of_nonneg_left (haa f))⟩,
    fun k => le_trans (harm_tangent he h0 ?_) hle⟩
  intro s
  have hh := harm (blend k f s)
  rwa [blend_good,blend_bad] at hh

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool
