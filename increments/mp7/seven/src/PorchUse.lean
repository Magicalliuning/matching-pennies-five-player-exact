import PorchLater
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {p : Bias} {t : Tab} {b : Bool} {i : Player} {S : Team} {F G : Kernel}
  {s x y c d a u v : ℝ}

lemma Setup.prior (H : Setup p t i S b F G s x y) :
    avg p F ∈ Set.Icc (0:ℝ) 1 ∧ avg p G ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Soft.avg_unit p (binary_unit H.fb),Soft.avg_unit p (binary_unit H.gb)⟩

lemma Setup.hard_cost (H : Setup p t i S b F G s x y) :
    spent 2 (avg p F) ≤ factor s x y := spent_high H.prior.1 H.range H.improved

lemma Setup.scalar (H : Setup p t i S b F G s x y)
    (ha : 0≤a) (hc : c ∈ Set.Icc (0:ℝ) (1/2))
    (hx : spent a (avg p F) ≤ u) (hy : wage c (avg p G) ≤ v)
    (h : gain s x y*u*v ≤ Petal.target*guard s x y a c) : False := by
  apply H.gap ha hc (rate_nn _ _) (H.offer hc)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hx H.gain_pos.le) hy
    (wage_nn hc H.prior.2)
    (mul_nonneg H.gain_pos.le ((spent_nn _ _).trans hx))).trans h

lemma Setup.shifted (H : Setup p t i S b F G s x y)
    (hc : c ∈ Set.Icc (0:ℝ) (1/2))
    (hg : 0<Petal.gain (s*y) (adjusted s x y)) (hu : adjusted s x y≤1)
    (he : Petal.Fits (s*y) (adjusted s x y) (avg p G) c)
    (ht : Transfer s x y c) : False := by
  let q := Petal.gain (s*y) (adjusted s x y)
  let v := Petal.target*(1-c*adjusted s x y)/(q*(1-c*avg p G))
  have hn := Petal.cp hc H.prior.2.2
  have hv : 0≤v := (div_pos
    (mul_pos (by norm_num [Petal.target]) (Petal.cp hc hu)) (mul_pos hg hn)).le
  have hp : Prices p i S b G hc v :=
    fun _ hh => H.restrict.up_fee H.range.rise hg hc he hh
  apply H.gap (a:=2) (by norm_num) hc hv hp
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H.hard_cost H.gain_pos.le)
    (mul_nonneg hv hn.le))
  have heq : v*(1-c*avg p G)=Petal.target*(1-c*adjusted s x y)/q := by
    have hq : 0<q := hg
    unfold v
    field_simp
  rw [heq,←mul_div_assoc,div_le_iff₀ (show 0<q from hg)]
  unfold Transfer at ht
  unfold q
  linarith only [mul_le_mul_of_nonneg_left ht (by norm_num [Petal.target] : 0≤Petal.target)]

lemma Setup.use_backup (H : Setup p t i S b F G s x y) (h : Backup s x y)
    (hs : 2/3<s*y) : False := by
  obtain ⟨_,hu,ht,hb⟩ := h
  have he : adjusted s x y ∈ Set.Ioc (0:ℝ) 1 := ⟨H.range.hx.1.trans_le H.range.rise,hu⟩
  have hg := petal_pos H.range.q he
  obtain ⟨c,hc,hf,hz⟩ := Petal.split_law ⟨hs,H.range.q.2.le⟩ he H.range.q.2 H.prior.2 hg
  rcases hz with ⟨rfl,hn⟩|hl
  · rcases hb with ht0|hk
    · exact H.shifted hc hg hu hf ht0
    exact H.scalar (by norm_num) hc H.hard_cost (wage_zero ⟨H.prior.2.1,hn⟩) hk
  exact H.shifted hc hg hu hf (H.transfer_up ht (by norm_num) hc hl hg)

open Cubes
open Cubes.Law

lemma strict_border {B : Region} (h : Range s x y) (hb : Law.on B (atP s x y))
    (hv : direct B (fun t _ y => border t y)=true) : 2/3<s*y := by
  obtain ⟨hp,hl,hh⟩ := hb.1
  change (B.x.small:ℝ)<B.x.scale*s at hl
  change (B.x.scale:ℝ)*s≤B.x.great at hh
  obtain ⟨u,h1,h2⟩ := exists_between hl
  have he : Law.on B ⟨u/B.x.scale,x/y,y⟩ := by
    exact ⟨⟨hp,by rw [mul_div_cancel₀ _ hp.ne'];exact h1,
      by rw [mul_div_cancel₀ _ hp.ne'];exact h2.le.trans hh⟩,hb.2⟩
  have ht := Law.nonneg he hv
  simp only [L,border,Law.minus,eval,Nat.cast_ofNat] at ht
  have hu := (div_lt_iff₀ hp).mpr (by rw [mul_comm];exact h2 : u < s*B.x.scale)
  linarith only [ht,mul_lt_mul_of_pos_right hu h.hy.1]

lemma near_node {B : Region} {k : Route} (H : Setup p t i S b F G s x y)
    (ha : Law.on B (atP s x y)) (hr : ready B k=true) : Near s x y := by
  have hc : (1/2:ℝ)∈Set.Icc (0:ℝ) (1/2) := by norm_num
  have hw := (wage_half H.prior.2).1
  cases k with
  | a => exact (H.scalar (by norm_num) hc (spent_low H.prior.1) hw (optA H.range ha hr)).elim
  | b => exact (H.scalar (by norm_num) hc (spent_low H.prior.1) (wage_Q H.prior.2 H.n)
      (optB H.range ha hr)).elim
  | c => exact (H.scalar (by norm_num) hc (spent_mid H.prior.1) hw (optC H.range ha hr)).elim
  | d => exact (H.scalar (by norm_num) hc H.hard_cost hw (optD H.range ha hr)).elim
  | near => exact near_of ha hr
  | e =>
    simp only [ready,Bool.and_eq_true] at hr
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := hr
    exact (H.use_backup (backup H.range ha h1 h2 h3 (.inr h4)) (strict_border H.range ha h1)).elim
  | f =>
    simp only [ready,Bool.and_eq_true] at hr
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := hr
    exact (H.use_backup (backup H.range ha h1 h2 h3 (.inl h4)) (strict_border H.range ha h1)).elim

theorem Setup.near (H : Setup p t i S b F G s x y) : Near s x y := by
  have main {B : Region} {r : Branch} (ha : Law.on B (atP s x y)) (hr : verify B r=true) :
      Near s x y := by
    induction r generalizing B with
    | node r => exact near_node (k:=r) H ha hr
    | fork d l r hl hh =>
      rw [verify,Bool.and_eq_true] at hr
      exact (Porch.split _ ha d).elim (fun u => hl u hr.1) (fun u => hh u hr.2)
  apply main _ certR
  have h := H.range
  change Law.on unit (atP s x y)
  norm_num [Law.on,unit,atP,Petal.Segment.inside]
  exact ⟨⟨h.hs.1,h.hs.2.le⟩,⟨div_pos h.hx.1 h.hy.1,(div_le_one h.hy.1).mpr h.order⟩,
    h.hy.1,h.hy.2⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
