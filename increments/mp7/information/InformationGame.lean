import Pareto
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Finite information inequalities on the support of the first law.
All logarithms are natural. The support hypothesis must be checked
before using any finite divergence in this file. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Information
open BinaryReduction BinaryReduction.Rigidity
noncomputable section
variable {α : Type} [Fintype α] {P Q μ f : α → ℝ} {z : ℝ}

structure Law (P : α → ℝ) : Prop where
  nn : ∀ x, 0≤P x
  total : ∑ x, P x=1

def Supported (P μ : α → ℝ) := ∀ x, 0<P x → 0<μ x

def entropy (P : α → ℝ) := ∑ x, -(P x*Real.log (P x))
def kl (P μ : α → ℝ) := ∑ x, P x*(Real.log (P x)-Real.log (μ x))
def mix (s x y : ℝ) := s*x+(1-s)*y
def mixLaw (P Q : α → ℝ) (s : ℝ) (x : α) := mix s (P x) (Q x)

lemma Law.mix (hp : Law P) (hq : Law Q) {s : ℝ} (hs : s∈Set.Icc (0:ℝ) 1) :
    Law (mixLaw P Q s) := by
  constructor
  · exact fun x => add_nonneg (mul_nonneg hs.1 (hp.nn x))
      (mul_nonneg (sub_nonneg.mpr hs.2) (hq.nn x))
  unfold mixLaw Information.mix
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hp.total,hq.total]
  ring

lemma kl_nonneg (hp : Law P) (hm : Law μ) (hh : Supported P μ) : 0≤kl P μ := by
  have h (x) : P x-μ x ≤ P x*(Real.log (P x)-Real.log (μ x)) := by
    rcases (hp.nn x).eq_or_lt with he|he
    · rw [←he,zero_mul];linarith only [hm.nn x]
    have hx := hh x he
    have hu := Real.log_le_sub_one_of_pos (div_pos hx he)
    rw [Real.log_div hx.ne' he.ne'] at hu
    have he' := mul_le_mul_of_nonneg_left hu he.le
    rw [mul_sub (P x) (μ x/P x),mul_div_cancel₀ _ he.ne'] at he'
    linarith only [he']
  have hl := Finset.sum_le_sum (s:=Finset.univ) fun x _ => h x
  rw [Finset.sum_sub_distrib,hp.total,hm.total,sub_self] at hl
  exact hl

def chance (μ f : α → ℝ) := ∑ x, μ x*f x

lemma atom (hp : Law P) (x : α) : P x≤1 :=
  (Finset.single_le_sum (fun a _ => hp.nn a) (Finset.mem_univ x)).trans_eq hp.total

lemma chance_bound (hp : Law P) (hm : Law μ) (hh : Supported P μ)
    (hf : ∀ x, 0≤f x) (hs : ∀ x, 0<P x → f x=1) :
    0<chance μ f ∧ -Real.log (chance μ f)≤kl P μ := by
  have hn (x) : 0≤μ x*f x := mul_nonneg (hm.nn x) (hf x)
  have hz : 0<chance μ f := by
    have he : ∃ x, 0<P x := by
      by_contra! h
      have ht := Finset.sum_nonpos (s:=Finset.univ) (fun x _ => h x)
      linarith only [ht,hp.total]
    obtain ⟨x,hx⟩ := he
    have ht : 0<μ x*f x := by rw [hs x hx,mul_one];exact hh x hx
    exact ht.trans_le (Finset.single_le_sum (fun x _ => hn x) (Finset.mem_univ x))
  let q := fun x => μ x*f x/chance μ f
  have hq : Law q := by
    refine ⟨fun x => div_nonneg (hn x) hz.le,?_⟩
    unfold q
    rw [←Finset.sum_div]
    exact div_self hz.ne'
  have h0 : Supported P q := by
    intro x hx
    unfold q
    rw [hs x hx,mul_one]
    exact div_pos (hh x hx) hz
  have h1 : kl P q=kl P μ+Real.log (chance μ f) := by
    have he : Real.log (chance μ f)=∑ x, P x*Real.log (chance μ f) := by
      rw [←Finset.sum_mul,hp.total,one_mul]
    unfold kl
    conv_rhs => rw [he,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rcases (hp.nn x).eq_or_lt with hx|hx
    · rw [←hx];ring
    unfold q
    rw [hs x hx,mul_one,Real.log_div (hh x hx).ne' hz.ne']
    ring
  exact ⟨hz,by linarith only [h1,kl_nonneg hp hq h0]⟩

def cond (μ f : α → ℝ) (x : α) := μ x*f x/chance μ f

lemma normalize (hm : Law μ) (hf : ∀ x, f x=0 ∨ f x=1) (hz : 0<chance μ f) :
    Law (cond μ f) ∧ Supported (cond μ f) μ ∧
      (∀ x, 0<cond μ f x → f x=1) ∧ kl (cond μ f) μ= -Real.log (chance μ f) := by
  have h1 : Law (cond μ f) := by
    constructor
    · intro x
      exact div_nonneg (mul_nonneg (hm.nn x) (by rcases hf x with h|h <;> norm_num [h])) hz.le
    unfold cond
    rw [←Finset.sum_div]
    exact div_self hz.ne'
  have h2 : Supported (cond μ f) μ := by
    intro x hx
    rcases (hm.nn x).eq_or_lt with he|he
    · unfold cond at hx; rw [←he,zero_mul,zero_div] at hx; exact (lt_irrefl _ hx).elim
    exact he
  have h3 (x) (hx : 0<cond μ f x) : f x=1 := by
    rcases hf x with h|h
    · unfold cond at hx;rw [h,mul_zero,zero_div] at hx;exact (lt_irrefl _ hx).elim
    exact h
  refine ⟨h1,h2,h3,?_⟩
  calc
    _ = ∑ x, cond μ f x * (-Real.log (chance μ f)) := by
      apply Finset.sum_congr rfl
      intro x _
      rcases (h1.nn x).eq_or_lt with he|he
      · rw [←he,zero_mul,zero_mul]
      congr 1
      unfold cond
      rw [h3 x he,mul_one,Real.log_div (h2 x he).ne' hz.ne']
      ring
    _ = _ := by rw [←Finset.sum_mul,h1.total,one_mul]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Information

namespace OMA.S_matching_pennies_pairwise_shared_dice.Information
open BinaryReduction BinaryReduction.Rigidity
noncomputable section
variable {n : ℕ} {P Q : Outcome n → ℝ} {p : Die n → I} {s : ℝ}

/-- One-edge marginal, with both labels retained. -/
def marginal (P : Outcome n → ℝ) (e : Die n) (b : Bool) :=
  ∑ z, if z e=b then P z else 0

lemma marginal_nn (hp : Law P) (e : Die n) (b : Bool) : 0≤marginal P e b := by
  apply Finset.sum_nonneg
  intro z _
  split
  · exact hp.nn z
  exact le_rfl

lemma binary_sum (P : Outcome n → ℝ) (e : Die n) (g : Bool → ℝ) :
    ∑ z, P z*g (z e) = ∑ b, marginal P e b * g b := by
  unfold marginal
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp [ite_mul]

lemma marginals (hp : Law P) (e : Die n) : Law (marginal P e) := by
  refine ⟨marginal_nn hp e,?_⟩
  have he := binary_sum P e (fun _ => 1)
  simpa [hp.total] using he.symm

lemma seen (hp : Law P) {z : Outcome n} (hz : 0<P z) (e : Die n) :
    0<marginal P e (z e) := by
  have hh (x : Outcome n) (_ : x∈Finset.univ) : 0≤ if x e=z e then P x else 0 := by
    split;exact hp.nn _;exact le_rfl
  exact lt_of_lt_of_le (by simpa using hz : 0<(if z e=z e then P z else 0))
    (Finset.single_le_sum hh (Finset.mem_univ z))

lemma mass_law (p : Die n → I) : Law (mass p) :=
  ⟨mass_good p,by simpa [avg] using avg_one p⟩

lemma bit_law (a : I) : Law (prob a) :=
  ⟨prob_nonneg a,by simp [prob]⟩

lemma leg_support (_hp : Law P) (ha : Supported P (mass p)) (e : Die n) :
    Supported (marginal P e) (prob (p e)) := by
  intro b hb
  have h : ∃ x, x e=b ∧ 0<P x := by
    by_contra! hf
    apply hb.not_ge
    apply Finset.sum_nonpos
    intro x _
    split
    · next he => exact hf x he
    exact le_rfl
  obtain ⟨x,rfl,hx⟩ := h
  exact support.mp (ha x hx) e

def cross (X Y : Bool → ℝ) := ∑ b, X b*Real.log (Y b)

lemma log_cost (hp : Law P) (ha : Supported P (mass p)) :
    kl P (mass p)= -entropy P-∑ e, cross (marginal P e) (prob (p e)) := by
  have h1 : ∑ z, P z*Real.log (mass p z) =
      ∑ e, cross (marginal P e) (prob (p e)) := by
    calc
      _ = ∑ z, ∑ e, P z * Real.log (prob (p e) (z e)) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [←Finset.mul_sum]
        rcases (hp.nn z).eq_or_lt with he|he
        · rw [←he,zero_mul,zero_mul]
        rw [mass_at,Real.log_prod (fun e _ => (support.mp (ha z he) e).ne')]
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => binary_sum P e (fun b => Real.log (prob (p e) b))
  unfold kl entropy
  simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_neg_distrib,neg_neg,h1]

def potential (P Q : Outcome n → ℝ) (s : ℝ) :=
  (∑ e, entropy (mixLaw (marginal P e) (marginal Q e) s)) -
    mix s (entropy P) (entropy Q)

lemma leg_identity (X Y Z : Bool → ℝ) (s : ℝ) :
    -mix s (cross X Z) (cross Y Z)=
      entropy (mixLaw X Y s)+kl (mixLaw X Y s) Z := by
  unfold mixLaw entropy kl cross mix
  simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem split (hp : Law P) (hq : Law Q) (ha : Supported P (mass p))
    (hb : Supported Q (mass p)) (s : ℝ) :
    mix s (kl P (mass p)) (kl Q (mass p)) =
      potential P Q s+∑ e, kl (mixLaw (marginal P e) (marginal Q e) s) (prob (p e)) := by
  have he := Finset.sum_congr
    (show (Finset.univ : Finset (Die n))=Finset.univ from rfl) fun e _ =>
      leg_identity (marginal P e) (marginal Q e) (prob (p e)) s
  simp only [Finset.sum_neg_distrib,Finset.sum_add_distrib,mix,←Finset.mul_sum] at he
  rw [log_cost hp ha,log_cost hq hb]
  unfold potential mix
  linarith only [he]

lemma weak (hp : Law P) (hq : Law Q) (ha : Supported P (mass p)) (hb : Supported Q (mass p))
    (hs : s∈Set.Icc (0:ℝ) 1) :
    potential P Q s ≤ mix s (kl P (mass p)) (kl Q (mass p)) := by
  rw [split hp hq ha hb]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro e _
  refine kl_nonneg ((marginals hp e).mix (marginals hq e) hs) (bit_law _) ?_
  intro b h
  rcases (marginal_nn hp e b).eq_or_lt with h1|h1
  · rcases (marginal_nn hq e b).eq_or_lt with h2|h2
    · simp [mixLaw,mix,←h1,←h2] at h
    exact leg_support hq hb e b h2
  exact leg_support hp ha e b h1

end
end OMA.S_matching_pennies_pairwise_shared_dice.Information


namespace OMA.S_matching_pennies_pairwise_shared_dice.Information
open BinaryReduction BinaryReduction.Rigidity
noncomputable section
variable {n : ℕ} {P Q : Outcome n → ℝ} {p : Die n → I} {s : ℝ}

def tilt (P Q : Outcome n → ℝ) (s : ℝ) (z : Outcome n) :=
  ∏ e, mixLaw (marginal P e) (marginal Q e) s (z e)

def edgeBias (hp : Law P) (hq : Law Q) (hs : s∈Set.Icc (0:ℝ) 1) (e : Die n) : I :=
  let h := (marginals hp e).mix (marginals hq e) hs
  ⟨_,h.nn true,atom h true⟩

lemma tilt_bit (hp : Law P) (hq : Law Q) (hs : s∈Set.Icc (0:ℝ) 1) (e : Die n) :
    prob (edgeBias hp hq hs e) = mixLaw (marginal P e) (marginal Q e) s := by
  have hh := ((marginals hp e).mix (marginals hq e) hs).total
  rw [Fintype.sum_bool] at hh
  funext b
  cases b
  · change 1-mixLaw _ _ _ true=_
    linarith only [hh]
  rfl

lemma tilt_mass (hp : Law P) (hq : Law Q) (hs : s∈Set.Icc (0:ℝ) 1) :
    mass (edgeBias hp hq hs)=tilt P Q s := by
  funext z
  rw [mass_at]
  exact Finset.prod_congr rfl fun e _ => congrFun (tilt_bit hp hq hs e) (z e)

lemma tilt_support (hp : Law P) (hq : Law Q) (hs : s∈Set.Ioo (0:ℝ) 1) :
    Supported P (tilt P Q s) ∧ Supported Q (tilt P Q s) := by
  constructor
  · intro z hz
    apply Finset.prod_pos
    intro e _
    exact add_pos_of_pos_of_nonneg (mul_pos hs.1 (seen hp hz e))
      (mul_nonneg (sub_nonneg.mpr hs.2.le) (marginal_nn hq _ _))
  intro z hz
  apply Finset.prod_pos
  intro e _
  exact add_pos_of_nonneg_of_pos (mul_nonneg hs.1.le (marginal_nn hp _ _))
    (mul_pos (sub_pos.mpr hs.2) (seen hq hz e))

theorem dual_identity (hp : Law P) (hq : Law Q) (hs : s∈Set.Ioo (0:ℝ) 1) :
    mix s (kl P (tilt P Q s)) (kl Q (tilt P Q s)) = potential P Q s := by
  have hh := Set.Ioo_subset_Icc_self hs
  obtain ⟨ha,hb⟩ := tilt_support hp hq hs
  rw [←tilt_mass hp hq hh] at ha hb ⊢
  rw [split hp hq ha hb]
  have he (e : Die n) : kl (mixLaw (marginal P e) (marginal Q e) s)
      (prob (edgeBias hp hq hh e))=0 := by
    rw [tilt_bit];simp [kl]
  simp only [he,Finset.sum_const_zero,add_zero]

lemma potential_cont (P Q : Outcome n → ℝ) : Continuous (potential P Q) := by
  apply Continuous.sub _ (by unfold mix;fun_prop)
  apply continuous_finsetSum
  intro e _
  apply continuous_finsetSum
  intro b _
  exact (Real.continuous_mul_log.comp (show Continuous
    (fun s => mixLaw (marginal P e) (marginal Q e) s b) by unfold mixLaw mix;fun_prop)).neg

lemma tilt_cont (P Q : Outcome n → ℝ) (z : Outcome n) :
    Continuous (fun s => tilt P Q s z) := by
  unfold tilt mixLaw mix
  fun_prop

lemma cost_cont {R : Outcome n → ℝ} (h : Law R)
    (hs : ∀ s∈Set.Ioo (0:ℝ) 1, Supported R (tilt P Q s)) :
    ContinuousOn (fun s => kl R (tilt P Q s)) (Set.Ioo (0:ℝ) 1) := by
  apply continuousOn_finsetSum
  intro z _
  rcases (h.nn z).eq_or_lt with hz|hz
  · simp only [←hz,zero_mul]
    exact continuousOn_const
  exact continuousOn_const.mul (continuousOn_const.sub
    ((tilt_cont P Q z).continuousOn.log (fun s h' => (hs s h' z hz).ne')))

end
end OMA.S_matching_pennies_pairwise_shared_dice.Information

namespace OMA.S_matching_pennies_pairwise_shared_dice.Information
open BinaryReduction BinaryReduction.Rigidity
noncomputable section
variable {n : ℕ} {P Q : Outcome n → ℝ} {u : ℝ}

/-- An interior reference suffices for strict inequalities, including
when the potential is maximized at a boundary weight. -/
lemma select {f g : ℝ → ℝ} (hu : 0<u)
    (hf : ContinuousOn f (Set.Ioo (0:ℝ) 1)) (hg : ContinuousOn g (Set.Ioo (0:ℝ) 1))
    (hp : ∀ s∈Set.Ioo (0:ℝ) 1, 0≤f s ∧ 0≤g s)
    {A : ℝ} (hA : A<u) (h : ∀ s∈Set.Ioo (0:ℝ) 1, mix s (f s) (g s) ≤ A) :
    ∃ s∈Set.Ioo (0:ℝ) 1, f s<u ∧ g s<u := by
  obtain ⟨d,hd,h1⟩ := exists_between (lt_min (by norm_num : (0:ℝ)<1/2) (div_pos (sub_pos.mpr hA) hu))
  obtain ⟨hd',h2⟩ := lt_min_iff.mp h1
  rw [lt_div_iff₀ hu] at h2
  have he : A<(1-d)*u := by linarith
  have hb : d∈Set.Ioo (0:ℝ) 1 := ⟨hd,by linarith⟩
  have hc : 1-d∈Set.Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  by_cases h0 : f d≤g d
  · have hl : g d<u := by
      apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hb.2.le)
      exact lt_of_le_of_lt ((le_add_of_nonneg_left (mul_nonneg hd.le (hp d hb).1)).trans
        (h d hb)) he
    exact ⟨d,hb,h0.trans_lt hl,hl⟩
  by_cases hk : g (1-d)≤f (1-d)
  · have hl : f (1-d)<u := by
      apply lt_of_mul_lt_mul_left _ hc.1.le
      exact lt_of_le_of_lt ((le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr hc.2.le) (hp _ hc).2)).trans (h _ hc)) he
    exact ⟨1-d,hc,hl,hk.trans_lt hl⟩
  have hsub : Set.Icc d (1-d) ⊆ Set.Ioo (0:ℝ) 1 :=
    fun _ hx => ⟨hd.trans_le hx.1,hx.2.trans_lt hc.2⟩
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc (by linarith : d≤1-d)
    ((hg.sub hf).mono hsub) (show (0:ℝ)∈Set.Icc (g d-f d) (g (1-d)-f (1-d)) from
      ⟨sub_nonpos.mpr (le_of_not_ge h0),sub_nonneg.mpr (le_of_not_ge hk)⟩)
  change g s-f s=0 at hs'
  have hlow := h s (hsub hs)
  rw [sub_eq_zero.mp hs'] at hlow
  unfold mix at hlow
  refine ⟨s,hsub hs,?_,?_⟩ <;> linarith only [hs',hlow,hA]

theorem interior (hp : Law P) (hq : Law Q) (hu : 0<u)
    (h : ∀ s∈Set.Icc (0:ℝ) 1, potential P Q s<u) :
    ∃ p : Die n → I, Supported P (mass p) ∧ Supported Q (mass p) ∧
      kl P (mass p)<u ∧ kl Q (mass p)<u := by
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (zero_le_one : (0:ℝ)≤1)) (potential_cont P Q).continuousOn
  have hh (s : ℝ) (hs : s∈Set.Ioo (0:ℝ) 1) : Law (tilt P Q s) := by
    rw [←tilt_mass hp hq (Set.Ioo_subset_Icc_self hs)]
    exact mass_law _
  have hf := cost_cont hp (fun s hs => (tilt_support hp hq hs).1)
  have hg := cost_cont hq (fun s hs => (tilt_support hp hq hs).2)
  obtain ⟨s,hs,hx,hy⟩ := select hu hf hg
    (fun a ha => ⟨kl_nonneg hp (hh a ha) (tilt_support hp hq ha).1,
      kl_nonneg hq (hh a ha) (tilt_support hp hq ha).2⟩)
    (h t ht) (fun a ha =>
      (dual_identity hp hq ha).trans_le (hmax (Set.Ioo_subset_Icc_self ha)))
  refine ⟨edgeBias hp hq (Set.Ioo_subset_Icc_self hs),?_⟩
  rw [tilt_mass]
  exact ⟨(tilt_support hp hq hs).1,(tilt_support hp hq hs).2,hx,hy⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Information


/-! Two laws describe the two winning faces. A player only has to
distinguish the two labels, and does not recover the entire input. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Information
open BinaryReduction BinaryReduction.Rigidity MeasureTheory
noncomputable section
variable {n : ℕ} {P Q : Outcome n → ℝ} {p : Die n → I} {c : ℝ}

def Covers (P Q : Outcome n → ℝ) :=
  ∀ x, 0<P x → ∀ y, 0<Q y → ∀ i : Fin n,
    ∃ e : Die n, i∈e.val ∧ x e=true ∧ y e=false

def row (t : Table n) (i : Fin n) (x : Outcome n) : I :=
  t i (fun d => x d.val)
def all (t : Table n) (b : Bool) (x : Outcome n) :=
  ∏ i, face b (row t i x)

lemma outcomes (t : Table n) (ht : Admissible t) (b : Bool) (x : Outcome n) :
    all t b x=0 ∨ all t b x=1 := by
  by_cases h : ∃ i, face b (row t i x)=0
  · obtain ⟨i,hi⟩ := h
    exact .inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  push Not at h
  right
  apply Finset.prod_eq_one
  intro i _
  have he := h i
  unfold row at he ⊢
  rcases ht.2 i (fun d => x d.val) with ha|ha <;>
    cases b <;> simp [ha,face] at he ⊢

lemma head_row {t : Table n} (ht : Admissible t) {x : Outcome n}
    (hx : all t true x=1) (i : Fin n) : row t i x=1 := by
  rcases ht.2 i (fun d => x d.val) with he|he
  · have hu : all t true x=0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [face,row,he])
    exact (zero_ne_one (hu.symm.trans hx)).elim
  exact he

lemma tail_row {t : Table n} (ht : Admissible t) {x : Outcome n}
    (hx : all t false x=1) (i : Fin n) : row t i x=0 := by
  rcases ht.2 i (fun d => x d.val) with he|he
  · exact he
  have hu : all t false x=0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [face,row,he])
  exact (zero_ne_one (hu.symm.trans hx)).elim

lemma covered {t : Table n} (ht : Admissible t) {x y : Outcome n}
    (hx : all t true x=1) (hy : all t false y=1) (i : Fin n) :
    ∃ e : Die n, i∈e.val ∧ x e=true ∧ y e=false := by
  by_contra! hn
  have he : row t i x ≤ row t i y := by
    apply ht.1 i
    intro d
    change x d.val≤y d.val
    cases h : x d.val
    · exact Bool.false_le _
    have hh := hn d.val d.property h
    cases h' : y d.val <;> simp [h'] at hh ⊢
  rw [head_row ht hx,tail_row ht hy] at he
  exact (not_le_of_gt (zero_lt_one : (0:I)<1)) he

open Classical in
def decoder (P : Outcome n → ℝ) : Table n := fun i u =>
  if ∃ x, 0<P x ∧ ∀ d : SeenDie n i, x d.val≤u d then 1 else 0

lemma decoder_valid (P : Outcome n → ℝ) : Admissible (decoder P) := by
  classical
  constructor
  · intro i x y he
    unfold decoder
    split
    · next h =>
      obtain ⟨u,hu,hm⟩ := h
      rw [if_pos (show ∃ z, 0<P z ∧ ∀ d : SeenDie n i, z d.val≤y d from
        ⟨u,hu,fun d => (hm d).trans (he d)⟩)]
    split <;> simp
  intro i x
  unfold decoder; split <;> simp

lemma decodes (h : Covers P Q) :
    (∀ x, 0<P x → all (decoder P) true x=1) ∧
      (∀ y, 0<Q y → all (decoder P) false y=1) := by
  classical
  constructor
  · intro x hx
    apply Finset.prod_eq_one
    intro i _
    have hh : ∃ z, 0<P z ∧ ∀ d : SeenDie n i, z d.val≤x d.val := ⟨x,hx,fun _ => le_rfl⟩
    simp only [row,decoder,if_pos hh,face,↓reduceIte]
    rfl
  intro y hy
  apply Finset.prod_eq_one
  intro i _
  have hn : ¬∃ z, 0<P z ∧ ∀ d : SeenDie n i, z d.val≤y d.val := by
    rintro ⟨z,hz,he⟩
    obtain ⟨e,hi,h1,h2⟩ := h z hz y hy i
    have h3 : z e≤y e := he ⟨e,hi⟩
    rw [h1,h2] at h3
    exact (by decide : ¬true≤false) h3
  simp only [row,decoder,if_neg hn,face,Bool.false_eq_true,↓reduceIte]
  norm_num

def Obstruction (n : ℕ) (c : ℝ) :=
  ∃ P Q : Outcome n → ℝ, Law P ∧ Law Q ∧ Covers P Q ∧
    ∀ s∈Set.Icc (0:ℝ) 1, potential P Q s < -Real.log c

theorem extract (hn : 2≤n) (hc : 0<c) (f : Profile n) (hf : ∀ i, Measurable (f i))
    (h : c<min (probAllHeads f) (probAllTails f)) : Obstruction n c := by
  obtain ⟨p,t,ht,hH,hT⟩ := Pareto.dominate hn f hf
  have ha : c<chance (mass p) (all t true) := (lt_min_iff.mp h).1.trans_le hH
  have hb : c<chance (mass p) (all t false) := (lt_min_iff.mp h).2.trans_le hT
  obtain ⟨hp,hp',hx,he⟩ := normalize (mass_law p) (outcomes t ht true) (hc.trans ha)
  obtain ⟨hq,hq',hy,hg⟩ := normalize (mass_law p) (outcomes t ht false) (hc.trans hb)
  refine ⟨_,_,hp,hq,fun x hu y hv i => covered ht (hx x hu) (hy y hv) i,?_⟩
  intro s hs
  apply lt_of_le_of_lt (weak hp hq hp' hq' hs)
  rw [he,hg]
  have hh := max_lt (neg_lt_neg (Real.log_lt_log hc ha)) (neg_lt_neg (Real.log_lt_log hc hb))
  unfold mix
  exact lt_of_le_of_lt (by
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (-Real.log (chance (mass p) (all t true)))
      (-Real.log (chance (mass p) (all t false)))) hs.1
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (-Real.log (chance (mass p) (all t true)))
      (-Real.log (chance (mass p) (all t false)))) (sub_nonneg.mpr hs.2)
    linarith only [h1,h2]) hh

lemma improve (hp : Law P) (hm : Supported P (mass p)) (_hc : 0<c)
    (t : Table n) (b : Bool) (h : ∀ z, 0<P z → all t b z=1)
    (hu : kl P (mass p) < -Real.log c) :
    c<chance (mass p) (all t b) := by
  obtain ⟨hz,he⟩ := chance_bound hp (mass_law p) hm
    (fun z => Finset.prod_nonneg (fun i _ => (face_range b (row t i z)).1)) h
  by_contra! hn
  linarith only [Real.log_le_log hz hn,he,hu]

theorem realize (hc : c∈Set.Ioo (0:ℝ) 1) (h : Obstruction n c) :
    ∃ (p : Die n → I) (t : Table n), Admissible t ∧
      c<probAllHeads (bprofile p t) ∧ c<probAllTails (bprofile p t) := by
  obtain ⟨P,Q,hp,hq,hs,ht⟩ := h
  obtain ⟨p,h1,h2,h3,h4⟩ := interior hp hq (neg_pos.mpr (Real.log_neg hc.1 hc.2)) ht
  obtain ⟨hp',hq'⟩ := decodes hs
  refine ⟨p,decoder P,decoder_valid _,?_,?_⟩
  · rw [head_eq];exact improve hp h1 hc.1 (decoder P) true hp' h3
  rw [tail_eq];exact improve hq h2 hc.1 (decoder P) false hq' h4

theorem counter_iff (hn : 2≤n) (hc : c∈Set.Ioo (0:ℝ) 1) :
    Obstruction n c ↔ ∃ f : Profile n, (∀ i, Measurable (f i)) ∧
      c < min (probAllHeads f) (probAllTails f) := by
  constructor
  · intro h
    obtain ⟨p,t,_,h1,h2⟩ := realize hc h
    exact ⟨bprofile p t,bprofile_meas p t,lt_min h1 h2⟩
  rintro ⟨f,hf,hh⟩
  exact extract hn hc.1 f hf hh

end
end OMA.S_matching_pennies_pairwise_shared_dice.Information

namespace OMA.S_matching_pennies_pairwise_shared_dice.Information
open BinaryReduction BinaryReduction.Rigidity MeasureTheory
noncomputable section
variable {n : ℕ} {P Q : Outcome n → ℝ}

lemma positive (n : ℕ) : 0<value n := by
  let a : I := ⟨1/2,by norm_num,by norm_num⟩
  let t : Table n := fun _ _ => a
  let p : Die n → I := fun _ => a
  have h0 := (mass_law p).total
  have h1 : 0<headPoly p t := by
    unfold headPoly t
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Finset.sum_mul,h0,one_mul]
    exact pow_pos (show 0<(a:ℝ) by norm_num [a]) n
  have h2 : 0<tailPoly p t := by
    unfold tailPoly t
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Finset.sum_mul,h0,one_mul]
    exact pow_pos (show 0<1-(a:ℝ) by norm_num [a]) n
  exact (lt_min h1 h2).trans_le ((value_attained n).2 ⟨(p,t),rfl⟩)

lemma below (hn : 2≤n) : value n < 1 := by
  obtain ⟨⟨p,t⟩,he⟩ := (value_attained n).1
  let i : Fin n := ⟨0,by omega⟩
  have hu : headPoly p t + tailPoly p t≤1 := by
    unfold headPoly tailPoly
    rw [←Finset.sum_add_distrib]
    conv_rhs => rw [←(mass_law p).total]
    apply Finset.sum_le_sum
    intro z _
    rw [←mul_add]
    apply mul_le_of_le_one_right (mass_good _ _)
    have h1 : (∏ j, (row t j z:ℝ))≤row t i z := by
      rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact mul_le_of_le_one_right (row _ _ _).property.1 (Finset.prod_le_one
        (fun j _ => (row t j z).property.1) (fun j _ => (row t j z).property.2))
    have h2 : (∏ j, (1-(row t j z:ℝ)))≤1-(row t i z:ℝ) := by
      rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact mul_le_of_le_one_right (sub_nonneg.mpr (row t i z).property.2)
        (Finset.prod_le_one (fun j _ => sub_nonneg.mpr (row t j z).property.2)
          (fun j _ => sub_le_self _ (row t j z).property.1))
    exact (add_le_add h1 h2).trans (show (row t i z:ℝ)+(1-(row t i z:ℝ))≤1 by linarith)
  change min (headPoly p t) (tailPoly p t)=_ at he
  linarith only [hu,he,min_le_left (headPoly p t) (tailPoly p t),
    min_le_right (headPoly p t) (tailPoly p t)]

theorem lower (hn : 2≤n) (hp : Law P) (hq : Law Q) (hs : Covers P Q) :
    ∃ s∈Set.Icc (0:ℝ) 1, -Real.log (value n)≤potential P Q s := by
  by_contra! hh
  obtain ⟨f,hf,hu⟩ := (counter_iff hn ⟨positive n,below hn⟩).mp ⟨P,Q,hp,hq,hs,hh⟩
  exact hu.not_ge (le_csSup (payoffs_bounded n) ⟨f,hf,rfl⟩)

theorem upper (hn : 2≤n) :
    ∃ P Q : Outcome n → ℝ, Law P ∧ Law Q ∧ Covers P Q ∧
      ∀ s∈Set.Icc (0:ℝ) 1, potential P Q s ≤ -Real.log (value n) := by
  obtain ⟨⟨p,t⟩,ht,he⟩ := (monotone_max hn).1
  have hh : value n≤chance (mass p) (all t true) := he.ge.trans (min_le_left _ _)
  have hl : value n≤chance (mass p) (all t false) := he.ge.trans (min_le_right _ _)
  obtain ⟨hp,ha,hx,h1⟩ := normalize (mass_law p) (outcomes t ht true) ((positive n).trans_le hh)
  obtain ⟨hq,hb,hy,h2⟩ := normalize (mass_law p) (outcomes t ht false) ((positive n).trans_le hl)
  refine ⟨_,_,hp,hq,fun x h y h' i => covered ht (hx x h) (hy y h') i,?_⟩
  intro s hs
  refine (weak hp hq ha hb hs).trans ?_
  rw [h1,h2]
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left (Real.log_le_log (positive n) hh) hs.1,
    mul_le_mul_of_nonneg_left (Real.log_le_log (positive n) hl) (sub_nonneg.mpr hs.2)]

def levels (n : ℕ) : Set ℝ :=
  {w | ∃ P Q : Outcome n → ℝ, Law P ∧ Law Q ∧ Covers P Q ∧
    IsGreatest (potential P Q '' Set.Icc (0:ℝ) 1) w}

theorem formula (hn : 2≤n) : IsLeast (levels n) (-Real.log (value n)) := by
  constructor
  · obtain ⟨P,Q,hp,hq,hs,h⟩ := upper hn
    obtain ⟨s,h₁,h₂⟩ := lower hn hp hq hs
    refine ⟨P,Q,hp,hq,hs,⟨s,h₁,le_antisymm (h s h₁) h₂⟩,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact h t ht
  rintro w ⟨P,Q,hp,hq,hs,h⟩
  obtain ⟨s,h₁,h₂⟩ := lower hn hp hq hs
  exact h₂.trans (h.2 ⟨s,h₁,rfl⟩)

lemma bench {r : ℝ} (hr : r∈Set.Ioo (0:ℝ) 1) (m : ℕ) :
    headScore m r (pairBias r)∈Set.Ioo (0:ℝ) 1 := by
  have h := bias_range hr
  exact ⟨mul_pos (pow_pos hr.1 _) (pow_pos h.1 _),
    (mul_le_of_le_one_right (pow_nonneg hr.1.le _) (pow_le_one₀ h.1.le h.2.le)).trans_lt
      (pow_lt_one₀ hr.1.le hr.2 (by decide))⟩

theorem odd_iff {r : ℝ} (hn : Odd n) (h5 : 5≤n) (hr : r∈Set.Ioo (0:ℝ) 1)
    (hb : headScore ((n-3)/2) r (pairBias r)=tailScore ((n-3)/2) r (pairBias r)) :
    IsGreatest (groupPairsValues ((n-3)/2)) (value n) ↔
    ∀ P Q : Outcome n → ℝ, Law P → Law Q → Covers P Q →
    ∃ s∈Set.Icc (0:ℝ) 1, -Real.log (headScore ((n-3)/2) r (pairBias r))≤potential P Q s := by
  rw [remaining_iff hn h5 hr hb]
  have he := not_congr (counter_iff (by omega : 2≤n) (bench hr ((n-3)/2)))
  unfold Obstruction at he
  push Not at he
  exact he.symm

end
end OMA.S_matching_pennies_pairwise_shared_dice.Information
