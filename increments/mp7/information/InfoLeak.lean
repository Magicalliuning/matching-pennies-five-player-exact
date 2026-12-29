import InfoCut
namespace OMA.S_matching_pennies_pairwise_shared_dice.Information
open BinaryReduction BinaryReduction.Rigidity
noncomputable section
variable {s : ℝ} {n : ℕ} {P Q : Outcome n → ℝ} {e : Die n} {X Y : Bool → ℝ}

lemma mix_laws (hx : Law X) (hy : Law Y) (hs : s∈Set.Ioo (0:ℝ) 1) :
    Supported X (mixLaw X Y s) ∧ Supported Y (mixLaw X Y s) := by
  constructor
  · intro x h
    exact add_pos_of_pos_of_nonneg (mul_pos hs.1 h) (mul_nonneg (sub_nonneg.mpr hs.2.le) (hy.nn x))
  intro x h
  exact add_pos_of_nonneg_of_pos (mul_nonneg hs.1.le (hx.nn x)) (mul_pos (sub_pos.mpr hs.2) h)

lemma mix_gain (X Y : Bool → ℝ) (s : ℝ) :
    entropy (mixLaw X Y s)=mix s (entropy X) (entropy Y)+
      mix s (kl X (mixLaw X Y s)) (kl Y (mixLaw X Y s)) := by
  simp only [entropy,kl,Fintype.sum_bool,mixLaw,mix]
  ring

lemma entropy_mix_lb (hx : Law X) (hy : Law Y) (hs : s∈Set.Ioo (0:ℝ) 1) :
    mix s (entropy X) (entropy Y)≤entropy (mixLaw X Y s) := by
  rw [mix_gain]
  have hm := hx.mix hy (Set.Ioo_subset_Icc_self hs)
  obtain ⟨h1,h2⟩ := mix_laws hx hy hs
  exact le_add_of_nonneg_right (add_nonneg
    (mul_nonneg hs.1.le (kl_nonneg hx hm h1))
    (mul_nonneg (sub_nonneg.mpr hs.2.le) (kl_nonneg hy hm h2)))

lemma upper_atom {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hs : s∈Set.Ioo (0:ℝ) 1) :
    a*(Real.log a-Real.log (mix s a b))≤a*(-Real.log s) := by
  rcases ha.eq_or_lt with h|h
  · rw [←h,zero_mul,zero_mul]
  have hh := Real.log_le_log (mul_pos hs.1 h)
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hs.2.le) hb) :
      s*a≤mix s a b)
  rw [Real.log_mul hs.1.ne' h.ne'] at hh
  exact mul_le_mul_of_nonneg_left (by unfold mix;linarith only [hh]) ha

lemma upper_mix (hx : Law X) (hy : Law Y) (hs : s∈Set.Ioo (0:ℝ) 1) :
    kl X (mixLaw X Y s)≤ -Real.log s := by
  have h := Finset.sum_le_sum (s:=Finset.univ)
    fun a _ => upper_atom (hx.nn a) (hy.nn a) hs
  rw [←Finset.sum_mul,hx.total,one_mul] at h
  exact h

lemma upper_mix_strict (hx : Law X) (hy : Law Y) (hs : s∈Set.Ioo (0:ℝ) 1)
    {b : Bool} (h1 : 0<X b) (h2 : 0<Y b) :
    kl X (mixLaw X Y s)< -Real.log s := by
  have h : kl X (mixLaw X Y s)<∑ a, X a*(-Real.log s) := by
    apply Finset.sum_lt_sum (fun i _ => upper_atom (hx.nn i) (hy.nn i) hs)
    refine ⟨b,Finset.mem_univ _,?_⟩
    have hu := Real.log_lt_log (mul_pos hs.1 h1)
      (lt_add_of_pos_right (s*X b) (mul_pos (sub_pos.mpr hs.2) h2))
    rw [Real.log_mul hs.1.ne' h1.ne'] at hu
    apply mul_lt_mul_of_pos_left _ h1
    unfold mix
    linarith only [hu]
  rwa [←Finset.sum_mul,hx.total,one_mul] at h

lemma swap_mix (X Y : Bool → ℝ) (s : ℝ) :
    mixLaw Y X (1-s)=mixLaw X Y s := by
  funext a
  unfold mixLaw mix
  ring

lemma cost_bounds (hx : Law X) (hy : Law Y) (hs : s∈Set.Ioo (0:ℝ) 1) :
    entropy (mixLaw X Y s)≤mix s (entropy X) (entropy Y)+bitEntropy s ∧
    (∀ b, 0<X b → 0<Y b →
      entropy (mixLaw X Y s)<mix s (entropy X) (entropy Y)+bitEntropy s) := by
  have hc := sub_pos.mpr hs.2
  have h1 := upper_mix hy hx (show 1-s∈Set.Ioo (0:ℝ) 1 from ⟨hc,sub_lt_self _ hs.1⟩)
  rw [swap_mix] at h1
  have hh := mul_le_mul_of_nonneg_left h1 hc.le
  rw [mix_gain]
  unfold bitEntropy mix
  constructor
  · linarith only [hh,mul_le_mul_of_nonneg_left (upper_mix hx hy hs) hs.1.le]
  intro b hb hk
  linarith only [hh,mul_lt_mul_of_pos_left (upper_mix_strict hx hy hs hb hk) hs.1]

lemma marginal_entropy (Q : Outcome n → ℝ) (e : Die n) :
    entropy (marginal (relabel e Q) e)=entropy (marginal Q e) := by
  simp only [entropy,Fintype.sum_bool,relabel_here,Bool.not_true,Bool.not_false]
  ring

theorem charge_bound (hp : Law P) (hq : Law Q) (hs : s∈Set.Ioo (0:ℝ) 1) (e : Die n) :
    potential P Q s - potential P (relabel e Q) s ≤ bitEntropy s ∧
    (∀ b, 0<marginal P e b → 0<marginal Q e b →
      potential P Q s - potential P (relabel e Q) s < bitEntropy s) := by
  have lo := entropy_mix_lb (marginals hp e) (marginals (relabel_law hq e) e) hs
  rw [marginal_entropy] at lo
  have hi := cost_bounds (marginals hp e) (marginals hq e) hs
  rw [sign_change]
  unfold edgeEntropy
  constructor
  · linarith only [lo,hi.1]
  intro b hb hq'
  linarith only [lo,hi.2 b hb hq']

theorem exact_charge (hp : Law P) (hq : Law Q) (hs : s∈Set.Ioo (0:ℝ) 1) :
    potential P Q s - potential P (relabel e Q) s = bitEntropy s ↔
      Decodes e P Q ∨ Decodes e Q P := by
  constructor
  · intro h
    have he (x y : Outcome n) (hx : 0<P x) (hy : 0<Q y) : x e≠y e := by
      intro hxy
      have hq' := seen hq hy e
      rw [←hxy] at hq'
      exact (charge_bound hp hq hs e).2 _ (seen hp hx e) hq' |>.ne <| h
    have ex {R : Outcome n → ℝ} (ha : Law R) : ∃ z, 0<R z := by
      by_contra! hn
      have hh := Finset.sum_nonpos (s:=Finset.univ) (fun z _ => hn z)
      linarith only [hh,ha.total]
    obtain ⟨x,hx⟩ := ex hp
    obtain ⟨y,hy⟩ := ex hq
    have hh := he x y hx hy
    cases he' : x e
    · right
      have h1 : y e=true := by cases hg : y e <;> simp [hg,he'] at hh ⊢
      constructor
      · intro z hz
        have ht := he x z hx hz
        cases hg : z e <;> simp [hg,he'] at ht ⊢
      intro z hz
      have ht := he z y hz hy
      cases hg : z e <;> simp [hg,h1] at ht ⊢
    left
    have h1 : y e=false := by cases hg : y e <;> simp [hg,he'] at hh ⊢
    constructor
    · intro z hz
      have ht := he z y hz hy
      cases hg : z e <;> simp [hg,h1] at ht ⊢
    intro z hz
    have ht := he x z hx hz
    cases hg : z e <;> simp [hg,he'] at ht ⊢
  rintro (h|h)
  · linarith only [edge_step hp hq h s]
  have ht : marginal (relabel e Q) e=fun b => if false=b then 1 else 0 := by
    funext b
    rw [relabel_here,const_bit hq h.1]
    cases b <;> simp
  rw [sign_change]
  unfold edgeEntropy entropy
  rw [const_bit hp h.2,const_bit hq h.1,ht]
  norm_num [Fintype.sum_bool,mixLaw,mix,bitEntropy]
  ring

end
end OMA.S_matching_pennies_pairwise_shared_dice.Information
