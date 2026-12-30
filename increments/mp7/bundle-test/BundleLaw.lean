import K3WGM

/-! Disjoint groups of dice can encode the four roles in a triangle
and a pair. The code can be nonlinear and can ignore inputs. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles
open BinaryReduction (I)
open BinaryReduction.Rigidity (prob prob_nonneg)
open K3WGM
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Roll (ι : Type) := ι → Bool
abbrev Kernel (ι : Type) := Roll ι → ℝ
abbrev Bias (ι : Type) := ι → I

def mass (p : Bias ι) (z : Roll ι) := ∏ d, prob (p d) (z d)
def avg (p : Bias ι) (g : Kernel ι) := ∑ z, mass p z * g z
omit [DecidableEq ι] in
lemma mass_good (p : Bias ι) (z : Roll ι) : 0≤mass p z :=
  Finset.prod_nonneg fun _ _ => prob_nonneg _ _
lemma avg_nonneg {g : Kernel ι} (hg : ∀ z, 0 ≤ g z) (p : Bias ι) :
    0 ≤ avg p g := Finset.sum_nonneg fun z _ => mul_nonneg (mass_good p z) (hg z)
lemma avg_one (p : Bias ι) : avg p (fun _ => 1) = 1 := by
  simp only [avg,mass,mul_one]
  rw [← Fintype.prod_sum (fun (d : ι) (b : Bool) => prob (p d) b)]
  exact Finset.prod_eq_one fun d _ => by simp [prob]
variable {S T U V : Finset ι} {f g h : Kernel ι} {p : Bias ι}

def patch (S : Finset ι) (z y : Roll ι) : Roll ι := fun d => if d ∈ S then y d else z d
def patchPerm (S : Finset ι) : Equiv (Roll ι × Roll ι) (Roll ι × Roll ι) where
  toFun a := (patch S a.1 a.2,patch S a.2 a.1)
  invFun a := (patch S a.1 a.2,patch S a.2 a.1)
  left_inv := by
    intro a
    ext d <;> simp [patch] <;> split <;> simp_all
  right_inv := by
    intro a
    ext d <;> simp [patch] <;> split <;> simp_all

lemma patch_mass (S : Finset ι) (p : Bias ι) (z y : Roll ι) :
    mass p (patch S z y) * mass p (patch S y z) = mass p z * mass p y := by
  simp only [mass,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro d _
  by_cases h : d ∈ S <;> simp [patch,h,mul_comm]

lemma patch_avg (S : Finset ι) (p : Bias ι) (f : Kernel ι) :
    avg p (fun z => avg p (fun y => f (patch S z y))) = avg p f := by
  let g : Roll ι × Roll ι → ℝ := fun a => mass p a.1 * mass p a.2 * f a.1
  calc
    _ = ∑ a, g ((patchPerm S) a) := by
      rw [Fintype.sum_prod_type]
      unfold avg
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro y _
      change mass p z * (mass p y * f (patch S z y)) =
        mass p (patch S z y) * mass p (patch S y z) * f (patch S z y)
      rw [patch_mass,mul_assoc]
    _ = ∑ a, g a := Equiv.sum_comp (patchPerm S) g
    _ = avg p f := by
      rw [Fintype.sum_prod_type]
      have hm : ∑ z, mass p z = 1 := by simpa [avg] using avg_one p
      unfold avg
      apply Finset.sum_congr rfl
      intro z _
      dsimp [g]
      rw [← Finset.sum_mul,← Finset.mul_sum,hm,mul_one]

def Uses (S : Finset ι) (f : Kernel ι) : Prop :=
  ∀ x y : Roll ι, (∀ d ∈ S, x d = y d) → f x = f y

lemma avg_mono (p : Bias ι) (h : ∀ z, f z ≤ g z) : avg p f ≤ avg p g :=
  Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (mass_good p z)

lemma avg_const (p : Bias ι) (c : ℝ) : avg p (fun _ => c) = c := by
  have he : ∑ z, mass p z = 1 := by simpa [avg] using avg_one p
  unfold avg
  rw [← Finset.sum_mul,he,one_mul]

lemma avg_law (p : Bias ι) (a b : ℝ) (f g : Kernel ι) :
    avg p (fun z => a * f z + b * g z) = a*avg p f+b*avg p g := by
  unfold avg
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => by dsimp only;ring

lemma avg_add (p : Bias ι) (f g : Kernel ι) :
    avg p (fun z => f z + g z) = avg p f+avg p g := by
  simpa only [one_mul] using avg_law p 1 1 f g

lemma avg_sub (p : Bias ι) (f g : Kernel ι) :
    avg p (fun z => f z - g z) = avg p f-avg p g := by
  simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using avg_law p 1 (-1) f g

lemma avg_left (p : Bias ι) (a : ℝ) (f : Kernel ι) :
    avg p (fun z => a * f z) = a*avg p f := by
  simpa only [zero_mul,add_zero] using avg_law p a 0 f f

lemma avg_right (p : Bias ι) (a : ℝ) (f : Kernel ι) :
    avg p (fun z => f z * a) = avg p f*a := by
  simpa only [mul_comm a] using avg_left p a f

lemma avg_compl (p : Bias ι) (f : Kernel ι) :
    avg p (fun z => 1 - f z) = 1 - avg p f := by
  rw [avg_sub,avg_one]

omit [Fintype ι] in
lemma Uses.union (hf : Uses S f) (hg : Uses T g) : Uses (S ∪ T) (fun z => f z*g z) := by
  intro x y he
  dsimp only
  rw [hf x y (fun d hd => he d (Finset.mem_union.mpr (.inl hd))),
    hg x y (fun d hd => he d (Finset.mem_union.mpr (.inr hd)))]

omit [Fintype ι] [DecidableEq ι] in
lemma Uses.weaken (hf : Uses S f) (hs : S ⊆ T) : Uses T f :=
  fun x y he => hf x y (fun d hd => he d (hs hd))

lemma Uses.indep (hf : Uses S f) (hg : Uses T g) (hd : Disjoint S T) (p : Bias ι) :
    avg p (fun z => f z*g z) = avg p f * avg p g := by
  rw [← patch_avg S p (fun z => f z * g z)]
  have hf' (x y : Roll ι) : f (patch S x y) = f y := by
    apply hf
    intro d he
    simp [patch,he]
  have hg' (x y : Roll ι) : g (patch S x y) = g x := by
    apply hg
    intro d he
    have hn := Finset.disjoint_right.mp hd he
    simp [patch,hn]
  simp only [hf',hg',avg_right,avg_left]

structure Split (S T U V : Finset ι) : Prop where
  outer : Disjoint S ((T ∪ U) ∪ V)
  third : Disjoint (T ∪ U) V
  first : Disjoint T U

omit [Fintype ι] [DecidableEq ι] in
lemma Uses.compl (hf : Uses S f) : Uses S (fun z => 1-f z) :=
  fun x y h => congrArg (fun a : ℝ => 1-a) (hf x y h)

omit [Fintype ι] in
lemma Uses.tri (hf : Uses T f) (hg : Uses U g) (hh : Uses V h) :
    Uses ((T ∪ U) ∪ V) (fun z => triT (f z) (g z) (h z)) := by
  intro x y he
  dsimp only
  rw [hf x y (fun d hd => he d (Finset.mem_union_left _
        (Finset.mem_union_left _ hd))),
    hg x y (fun d hd => he d (Finset.mem_union_left _ (Finset.mem_union_right _ hd))),
    hh x y (fun d hd => he d (Finset.mem_union_right _ hd))]

lemma tri_mean (p : Bias ι) (hs : Split S T U V) (hf : Uses T f)
    (hg : Uses U g) (hh : Uses V h) :
    avg p (fun z => triT (f z) (g z) (h z))=triT (avg p f) (avg p g) (avg p h) := by
  have hv := Finset.disjoint_union_left.mp hs.third
  unfold triT
  simp only [show ∀ z, 2*f z*g z*h z=2*(f z*g z*h z) by intro; ring]
  rw [avg_add,avg_sub,avg_sub,avg_sub,avg_one,hf.indep hg hs.first,
    hf.indep hh hv.1,hg.indep hh hv.2,avg_left,(hf.union hg).indep hh hs.third,
    hf.indep hg hs.first]
  ring

variable {q : Kernel ι} {H L : Kernel ι} {a : I} {k : ℕ} {w : ℝ}

lemma trade (p : Bias ι) (hs : Split S T U V) (hq : Uses S q) (hf : Uses T f)
    (hg : Uses U g) (hh : Uses V h) :
    avg p (fun z => q z*(f z*g z*h z))=avg p q*(avg p f*avg p g*avg p h) ∧
    avg p (fun z => (1-q z)*triT (f z) (g z) (h z))=
      (1-avg p q)*triT (avg p f) (avg p g) (avg p h) := by
  constructor
  · rw [hq.indep ((hf.union hg).union hh) hs.outer,
      (hf.union hg).indep hh hs.third,hf.indep hg hs.first]
  rw [hq.compl.indep (hf.tri hg hh) hs.outer,avg_compl,tri_mean p hs hf hg hh]

lemma unit (p : Bias ι) (hf : ∀ z, f z=0 ∨ f z=1) :
    avg p f ∈ Set.Icc (0:ℝ) 1 := by
  have he (z : Roll ι) : f z∈Set.Icc (0:ℝ) 1 := by
    rcases hf z with h|h <;> simp [h]
  exact ⟨avg_nonneg (fun z => (he z).1) p,
    (avg_mono (g:=fun _ => 1) p (fun z => (he z).2)).trans_eq (avg_one p)⟩

lemma bound (p : Bias ι) {G : Kernel ι} (hle : ∀ z, H z ≤ 1) (h0 : ∀ z, 0≤G z)
    (he : ∀ z, 0<mass p z → 0<H z → G z=1) :
    avg p H ≤ avg p G := by
  apply Finset.sum_le_sum
  intro z _
  rcases (mass_good p z).eq_or_lt with hz|hz
  · rw [←hz,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ hz.le
  rcases le_or_gt (H z) 0 with h|h
  · exact h.trans (h0 z)
  rw [he z hz h]
  exact hle z

theorem bundle_bound (k : ℕ) (a : I)
    (hH0 : ∀ z, H z∈Set.Icc (0:ℝ) 1) (hT0 : ∀ z, L z∈Set.Icc (0:ℝ) 1)
    (hw : IsGreatest (groupPairsValues (k+1)) w)
    (hs : Split S T U V) (hq : Uses S q) (hf : Uses T f)
    (hg : Uses U g) (hh : Uses V h)
    (hqb : ∀ z, q z=0 ∨ q z=1) (hfb : ∀ z, f z=0 ∨ f z=1)
    (hgb : ∀ z, g z=0 ∨ g z=1) (hhb : ∀ z, h z=0 ∨ h z=1)
    (h1 : ∀ z, 0<mass p z → 0<H z →
      q z=1 ∧ f z=1 ∧ g z=1 ∧ h z=1)
    (h2 : ∀ z, 0<mass p z → 0<L z →
      q z=0 ∧ f z+g z+h z≤1) :
    min ((a:ℝ)^k*avg p H) ((1-(a:ℝ))^k*avg p L) ≤ w := by
  obtain ⟨hu,hv⟩ := trade p hs hq hf hg hh
  have hH : avg p H ≤ avg p q*(avg p f*avg p g*avg p h) := by
    rw [←hu]
    apply bound p (fun z => (hH0 z).2)
    · intro z
      rcases hqb z with b|b <;> rcases hfb z with c|c <;>
        rcases hgb z with d|d <;> rcases hhb z with e|e <;> norm_num [b,c,d,e]
    intro z hz hx
    obtain ⟨h0,h3,h4,h5⟩ := h1 z hz hx
    simp [h0,h3,h4,h5]
  have hT : avg p L ≤ (1-avg p q)*triT (avg p f) (avg p g) (avg p h) := by
    rw [←hv]
    apply bound p (fun z => (hT0 z).2)
    · intro z
      rcases hqb z with b|b <;> rcases hfb z with c|c <;>
        rcases hgb z with d|d <;> rcases hhb z with e|e <;> norm_num [triT,b,c,d,e]
    intro z hz hx
    obtain ⟨h0,h3⟩ := h2 z hz hx
    rcases hfb z with c|c <;> rcases hgb z with d|d <;> rcases hhb z with e|e <;>
      (norm_num [triT,h0,c,d,e]; all_goals norm_num [c,d,e] at h3)
  exact wgm_dom_floorPay_le (k:=k) (b:=a) (by omega) (by omega) hw
    (avg_nonneg (fun z => (hH0 z).1) p) (avg_nonneg (fun z => (hT0 z).1) p) (unit p hqb) (unit p hfb) (unit p hgb) (unit p hhb)
    hH (mul_le_mul hH hT (avg_nonneg (fun z => (hT0 z).1) p) ((avg_nonneg (fun z => (hH0 z).1) p).trans hH))

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles
