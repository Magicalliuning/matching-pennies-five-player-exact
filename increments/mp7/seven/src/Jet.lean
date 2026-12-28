import Pivot

/-! Exact finite expansion of a product along a two-term probability path. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
open Filter Topology
noncomputable section

def Expands (f : ℝ → ℝ) (a b c : ℝ) : Prop :=
  ∃ r : ℝ → ℝ, Continuous r ∧ ∀ s : ℝ,
    f s = a + s*b + s^2*(c + s*r s)

lemma Expands.const (a : ℝ) : Expands (fun _ => a) a 0 0 := by
  exact ⟨fun _ => 0,continuous_const,fun s => by ring⟩

lemma Expands.poly (a b c : ℝ) :
    Expands (fun s => a + s*b + s^2*c) a b c := by
  exact ⟨fun _ => 0,continuous_const,fun s => by ring⟩

lemma Expands.add {f g : ℝ → ℝ} {a b c d e k : ℝ}
    (hf : Expands f a b c) (hg : Expands g d e k) :
    Expands (fun s => f s + g s) (a+d) (b+e) (c+k) := by
  obtain ⟨r,hr,her⟩ := hf
  obtain ⟨t,ht,het⟩ := hg
  exact ⟨fun x => r x + t x,hr.add ht,fun s => by dsimp only; rw [her,het]; ring⟩

lemma Expands.scale {f : ℝ → ℝ} {a b c : ℝ}
    (hf : Expands f a b c) (d : ℝ) :
    Expands (fun s => d * f s) (d*a) (d*b) (d*c) := by
  obtain ⟨r,hr,her⟩ := hf
  exact ⟨fun x => d*r x,continuous_const.mul hr,fun s => by dsimp only; rw [her]; ring⟩

lemma Expands.multiply {f : ℝ → ℝ} {b c : ℝ} (hf : Expands f 1 b c) (d e : ℝ) :
    Expands (fun s => (1+s*d+s^2*e)*f s) 1 (d+b) (e+c+d*b) := by
  obtain ⟨r,hr,her⟩ := hf
  refine ⟨fun s => (1+s*d+s^2*e)*r s+d*c+e*b+s*e*c,by fun_prop,?_⟩
  intro s
  dsimp only
  rw [her]
  ring

lemma Expands.sum {α : Type} (S : Finset α)
    (f : α → ℝ → ℝ) (a b c : α → ℝ)
    (hf : ∀ i, Expands (f i) (a i) (b i) (c i)) :
    Expands (fun s => ∑ i ∈ S, f i s) (∑ i ∈ S, a i) (∑ i ∈ S, b i) (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Expands.const 0
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

lemma Expands.prod {α : Type} (S : Finset α) (a b : α → ℝ) :
    Expands (fun s => ∏ i ∈ S, (1+s*a i+s^2*b i)) 1 (∑ i ∈ S, a i)
      ((∑ i ∈ S, b i) + ((∑ i ∈ S, a i)^2-(∑ i ∈ S, (a i)^2))/2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Expands.const 1
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    convert ih.multiply (a i) (b i) using 1
    ring

lemma Expands.rises {f : ℝ → ℝ} {v c : ℝ}
    (h : Expands f v 0 c) (hc : 0 < c) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), v < f s := by
  obtain ⟨r,hr,he⟩ := h
  have hcont : Continuous (fun s : ℝ => c+s*r s) := by fun_prop
  have hpos : ∀ᶠ s in 𝓝 (0:ℝ), 0 < c+s*r s :=
    hcont.continuousAt.eventually (lt_mem_nhds (by simpa using hc))
  filter_upwards [hpos.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hsp
  change 0 < s at hsp
  rw [he,mul_zero,add_zero]
  exact lt_add_of_pos_right _ (mul_pos (sq_pos_of_pos hsp) hs)

def signal (p : Bias) (d : Axis) (z : Roll) : ℝ :=
  (if z d then 1 else 0) - (p d:ℝ)

abbrev Dir := Axis → ℝ

def test (p : Bias) (a : Dir) (z : Roll) := ∑ d, a d * signal p d z

def first (p : Bias) (f : Roll → ℝ) (a : Dir) :=
  ∑ z, mass p z * f z * test p a z

def second (p : Bias) (f : Roll → ℝ) (a : Dir) :=
  ∑ z, mass p z * f z * ((test p a z)^2 - ∑ d, (a d * signal p d z)^2)/2

def speed (p : Bias) (a b : Dir) (s : ℝ) (d : Axis) :=
  (p d:ℝ)+(p d:ℝ)*(1-(p d:ℝ))*(s*a d+s^2*b d)

def pathSum (p : Bias) (f : Roll → ℝ) (a b : Dir) (s : ℝ) :=
  ∑ z, mass p z * f z * ∏ d, (1+s*(a d * signal p d z)+s^2*(b d * signal p d z))

lemma path_expands (p : Bias) (f : Roll → ℝ) (a b : Dir) :
    Expands (pathSum p f a b) (avg p f) (first p f a) (first p f b+second p f a) := by
  unfold pathSum avg first second test
  rw [← Finset.sum_add_distrib]
  apply Expands.sum
  intro z
  have h := (Expands.prod Finset.univ (fun d => a d * signal p d z)
    (fun d => b d * signal p d z)).scale (mass p z * f z)
  rw [mul_one, mul_add (mass p z * f z), ← mul_div_assoc] at h
  exact h

lemma speed_ok (p : Bias) (a b : Dir) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ d : Axis, speed p a b s d ∈ Set.Icc (0:ℝ) 1 := by
  rw [Filter.eventually_all]
  intro d
  have hc : Continuous (fun s => speed p a b s d) := by unfold speed; fun_prop
  rcases (p d).property.1.eq_or_lt with h0 | h0
  · exact Filter.Eventually.of_forall fun s => by simp [speed,← h0]
  rcases (p d).property.2.eq_or_lt with h1 | h1
  · exact Filter.Eventually.of_forall fun s => by simp [speed,h1]
  have h : (fun s => speed p a b s d) 0 ∈ Set.Ioo (0:ℝ) 1 := by
    simpa [speed] using (show (p d:ℝ) ∈ Set.Ioo (0:ℝ) 1 from ⟨h0,h1⟩)
  exact (hc.continuousAt.eventually (isOpen_Ioo.mem_nhds h)).mono
    fun _ hs => Set.Ioo_subset_Icc_self hs

lemma path_attain {p : Bias} {a b : Dir} {s : ℝ}
    (h : ∀ d : Axis, speed p a b s d ∈ Set.Icc (0:ℝ) 1) :
    ∃ q : Bias, ∀ f, pathSum p f a b s = avg q f := by
  let q : Bias := fun d => ⟨_,h d⟩
  refine ⟨q,fun f => ?_⟩
  unfold pathSum avg
  apply Finset.sum_congr rfl
  intro z _
  rw [mul_right_comm, mass_at, mass_at, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro d _
  unfold prob signal q
  dsimp only
  unfold speed
  cases hx : z d <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
