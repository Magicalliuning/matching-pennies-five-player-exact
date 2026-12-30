import TenHubs

/-! Classify the unique 10-edge no-leaf graph surviving `TenGraph.Conditions`:
degree sequence `(2, 2, 2, 3, 3, 4, 4)` with edges
`(0,5), (0,6), (1,3), (1,6), (2,4), (2,5), (3,4), (3,6), (4,5), (5,6)`. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenGraph
open BinaryReduction BinaryReduction.Rigidity Wire
noncomputable section

def tenPairs : Fin 10 → Fin 7 × Fin 7 :=
  ![(0, 5), (0, 6), (1, 3), (1, 6), (2, 4), (2, 5), (3, 4), (3, 6), (4, 5), (5, 6)]

structure TenFrame (p : Bias) where
  v : Fin 7 ≃ Player
  e : Fin 10 → Axis
  e_eq : ∀ k : Fin 10, e k = spoke (v (tenPairs k).1) (v (tenPairs k).2)
  live_e : ∀ k : Fin 10, e k ∈ live p
  inj : Function.Injective e
  ports0 : ports p (v 0) = {e 0, e 1}
  ports1 : ports p (v 1) = {e 2, e 3}
  ports2 : ports p (v 2) = {e 4, e 5}
  ports3 : ports p (v 3) = {e 2, e 6, e 7}
  ports4 : ports p (v 4) = {e 4, e 6, e 8}
  ports5 : ports p (v 5) = {e 0, e 5, e 8, e 9}
  ports6 : ports p (v 6) = {e 1, e 3, e 7, e 9}

private lemma ports_eq_of_fan {p : Bias} {i : Player} {S : Team} (hfan : fan p i = S) : ports p i = S.image (fun j => spoke i j) := by
  ext d
  simp only [Finset.mem_image, ports, Finset.mem_filter]
  constructor
  · rintro ⟨hd, hid⟩
    obtain ⟨j, hj, hne⟩ : ∃ j ∈ d.val, j ≠ i := by
      have h1 : (d.val.erase i).card = 1 := by
        rw [Finset.card_erase_of_mem hid, d.property]
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (d.val.erase i).card)
      exact ⟨j, Finset.mem_of_mem_erase hj, Finset.ne_of_mem_erase hj⟩
    have hsp : d = spoke i j := spoke_only hne.symm hid hj
    have hlink : Link p i j := ⟨hne.symm, hsp ▸ hd⟩
    refine ⟨j, hfan ▸ mem_fan.mpr hlink, hsp.symm⟩
  · rintro ⟨j, hj, rfl⟩
    have hlink : Link p i j := mem_fan.mp (hfan.symm ▸ hj)
    refine ⟨hlink.2, ?_⟩
    simp [spoke, hlink.1]

namespace Conditions
variable {p : Bias} (h : Conditions p)
include h

private lemma deg_mid {x : Player} (ht : x ∉ tips p) (hh : x ∉ high p) :
    (ports p x).card = 3 := by
  have h1 := h.not_tip ht
  have h2 : ¬(4 ≤ (ports p x).card) := fun hc => hh (high_mem.mpr hc)
  omega

set_option maxHeartbeats 800000 in
theorem unique_frame : Nonempty (TenFrame p) := by
  classical
  obtain ⟨u5, u6, h56, hhigh⟩ := Finset.card_eq_two.mp h.two_high
  have hu5 : u5 ∈ high p := by rw [hhigh]; simp
  have hu6 : u6 ∈ high p := by rw [hhigh]; simp
  have hdeg5 : (ports p u5).card = 4 := h.high_four hu5
  have hdeg6 : (ports p u6).card = 4 := h.high_four hu6
  have htip5 : u5 ∉ tips p := high_not_tip hu5
  have htip6 : u6 ∉ tips p := high_not_tip hu6
  let mid : Team := (high p ∪ tips p)ᶜ
  have hdisj_ht : Disjoint (high p) (tips p) := by
    rw [Finset.disjoint_left]; intro x hx; exact high_not_tip hx
  have hmid_card : mid.card = 2 := by
    unfold mid
    rw [Finset.card_compl, Finset.card_union_of_disjoint hdisj_ht, h.two_high, h.three_tips]
    rfl
  have hsat5_le : (satellites p u5).card ≤ 2 := by have := h.twice u5; omega
  have hsat6_le : (satellites p u6).card ≤ 2 := by have := h.twice u6; omega
  have htips_cover : tips p = satellites p u5 ∪ satellites p u6 := by
    ext x
    simp only [Finset.mem_union, satellite_iff]
    constructor
    · intro hx
      obtain ⟨j, hj, hlink⟩ := h.attach x hx
      rw [hhigh, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact .inl ⟨hlink.flip, hx⟩
      · exact .inr ⟨hlink.flip, hx⟩
    · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
  -- Step 1: `satellites p u5 ∩ satellites p u6` must be nonempty!
  have hinter : (satellites p u5 ∩ satellites p u6).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdisj_sat : Disjoint (satellites p u5) (satellites p u6) :=
      Finset.disjoint_iff_inter_eq_empty.mpr hempty
    have hsum : (satellites p u5).card + (satellites p u6).card = 3 := by
      rw [← Finset.card_union_of_disjoint hdisj_sat, ← htips_cover, h.three_tips]
    -- Helper: if one high vertex `a` has 2 satellites and the other `b` has 1, contradiction!
    have hcontra (a b : Player) (hab : a ≠ b) (ha : a ∈ high p) (hb : b ∈ high p)
        (hpair : high p = {a, b})
        (hsa : (satellites p a).card = 2) (hsb : (satellites p b).card = 1)
        (hd : Disjoint (satellites p a) (satellites p b)) : False := by
      obtain ⟨t0, t1, ht01, hta⟩ := Finset.card_eq_two.mp hsa
      have ht0_a : t0 ∈ satellites p a := by rw [hta]; simp
      have ht1_a : t1 ∈ satellites p a := by rw [hta]; simp
      obtain ⟨m0, hm0_link, hm0_nt, hm0_fan⟩ := h.mate ht0_a
      obtain ⟨m1, hm1_link, hm1_nt, hm1_fan⟩ := h.mate ht1_a
      have hm0_nb : m0 ≠ b := by
        intro hmb
        have ht0_b : t0 ∈ satellites p b := satellite_iff.mpr
          ⟨(mem_fan.mp (by rw [hm0_fan, hmb]; simp)).flip, (satellite_iff.mp ht0_a).2⟩
        exact Finset.disjoint_left.mp hd ht0_a ht0_b
      have hm1_nb : m1 ≠ b := by
        intro hmb
        have ht1_b : t1 ∈ satellites p b := satellite_iff.mpr
          ⟨(mem_fan.mp (by rw [hm1_fan, hmb]; simp)).flip, (satellite_iff.mp ht1_a).2⟩
        exact Finset.disjoint_left.mp hd ht1_a ht1_b
      have hm0_ne : m0 ≠ m1 := by
        rintro rfl
        exact ht01 (h.different (satellite_iff.mp ht0_a).2 (satellite_iff.mp ht1_a).2
          (hm0_fan.trans hm1_fan.symm))
      have hm0_mid : m0 ∈ mid := by
        simp [mid, hpair, hm0_link.1.symm, hm0_nb, hm0_nt]
      have hm1_mid : m1 ∈ mid := by
        simp [mid, hpair, hm1_link.1.symm, hm1_nb, hm1_nt]
      have hsub_a : ({t0, t1, m0, m1} : Team) ⊆ fan p a := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact mem_fan.mpr (satellite_iff.mp ht0_a).1
        · exact mem_fan.mpr (satellite_iff.mp ht1_a).1
        · exact mem_fan.mpr hm0_link
        · exact mem_fan.mpr hm1_link
      have ht0_m0 : t0 ≠ m0 := fun e => hm0_nt (e ▸ (satellite_iff.mp ht0_a).2)
      have ht0_m1 : t0 ≠ m1 := fun e => hm1_nt (e ▸ (satellite_iff.mp ht0_a).2)
      have ht1_m0 : t1 ≠ m0 := fun e => hm0_nt (e ▸ (satellite_iff.mp ht1_a).2)
      have ht1_m1 : t1 ≠ m1 := fun e => hm1_nt (e ▸ (satellite_iff.mp ht1_a).2)
      have hcard4 : ({t0, t1, m0, m1} : Team).card = 4 := by
        simp [ht01, ht0_m0, ht0_m1, ht1_m0, ht1_m1, hm0_ne]
      have hfan_a : fan p a = {t0, t1, m0, m1} :=
        (Finset.eq_of_subset_of_card_le hsub_a (by rw [fan_card, h.high_four ha, hcard4])).symm
      have hb_not_a : b ∉ fan p a := by
        rw [hfan_a]; simp [show b ≠ t0 from fun e => high_not_tip hb (e ▸ (satellite_iff.mp ht0_a).2),
          show b ≠ t1 from fun e => high_not_tip hb (e ▸ (satellite_iff.mp ht1_a).2),
          hm0_nb.symm, hm1_nb.symm]
      have ha_not_b : a ∉ fan p b := fun h0 => hb_not_a (symmetry.mp h0)
      have hsub_b : fan p b ⊆ satellites p b ∪ mid := by
        intro x hx
        by_cases hxt : x ∈ tips p
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxt⟩)
        · refine Finset.mem_union_right _ (Finset.mem_compl.mpr ?_)
          simp only [Finset.mem_union, hpair, Finset.mem_insert, Finset.mem_singleton, hxt, or_false]
          rintro (hxa | hxb)
          · exact ha_not_b (hxa ▸ hx)
          · exact no_self p b (hxb ▸ hx)
      have hle := Finset.card_le_card hsub_b
      have hle2 := hle.trans (Finset.card_union_le _ _)
      rw [fan_card, h.high_four hb, hsb, hmid_card] at hle2
      omega
    rcases (by omega : ((satellites p u5).card = 2 ∧ (satellites p u6).card = 1) ∨
        ((satellites p u6).card = 2 ∧ (satellites p u5).card = 1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hcontra u5 u6 h56 hu5 hu6 hhigh h1 h2 hdisj_sat
    · exact hcontra u6 u5 h56.symm hu6 hu5 (by rw [hhigh, Finset.pair_comm]) h1 h2 hdisj_sat.symm
  -- Step 2: pick shared tip `v0`, distinct other tips `v1` (at u6) and `v2` (at u5)
  obtain ⟨v0, hv0⟩ := hinter
  have hv0_5 : v0 ∈ satellites p u5 := (Finset.mem_inter.mp hv0).1
  have hv0_6 : v0 ∈ satellites p u6 := (Finset.mem_inter.mp hv0).2
  have hv0_tip : v0 ∈ tips p := (satellite_iff.mp hv0_5).2
  have hfan0 : fan p v0 = {u5, u6} := by
    have hsub : ({u5, u6} : Team) ⊆ fan p v0 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_fan.mpr (satellite_iff.mp hv0_5).1.flip
      · exact mem_fan.mpr (satellite_iff.mp hv0_6).1.flip
    exact (Finset.eq_of_subset_of_card_le hsub
      (by rw [fan_card, tip_mem.mp hv0_tip, Finset.card_pair h56])).symm
  have hlink56 : Link p u5 u6 :=
    h.closed v0 u5 u6 (tip_mem.mp hv0_tip) (satellite_iff.mp hv0_5).1.flip (satellite_iff.mp hv0_6).1.flip h56
  have hrem_card : ((tips p).erase v0).card = 2 := by
    rw [Finset.card_erase_of_mem hv0_tip, h.three_tips]
  obtain ⟨t1, t2, ht12, htrem⟩ := Finset.card_eq_two.mp hrem_card
  have ht1_mem : t1 ∈ (tips p).erase v0 := by rw [htrem]; simp
  have ht2_mem : t2 ∈ (tips p).erase v0 := by rw [htrem]; simp
  have ht1_tip : t1 ∈ tips p := Finset.mem_of_mem_erase ht1_mem
  have ht2_tip : t2 ∈ tips p := Finset.mem_of_mem_erase ht2_mem
  have ht1_ne0 : t1 ≠ v0 := Finset.ne_of_mem_erase ht1_mem
  have ht2_ne0 : t2 ≠ v0 := Finset.ne_of_mem_erase ht2_mem
  -- Neither t1 nor t2 can be in BOTH satellites p u5 and satellites p u6
  have hnot_both (x : Player) (hxt : x ∈ tips p) (hne0 : x ≠ v0) :
      ¬(x ∈ satellites p u5 ∧ x ∈ satellites p u6) := by
    rintro ⟨hx5, hx6⟩
    have hfx : fan p x = {u5, u6} := by
      have hsub : ({u5, u6} : Team) ⊆ fan p x := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact mem_fan.mpr (satellite_iff.mp hx5).1.flip
        · exact mem_fan.mpr (satellite_iff.mp hx6).1.flip
      exact (Finset.eq_of_subset_of_card_le hsub
        (by rw [fan_card, tip_mem.mp hxt, Finset.card_pair h56])).symm
    exact hne0 (h.different hxt hv0_tip (hfx.trans hfan0.symm))
  -- Also t1 and t2 cannot BOTH be in satellites p u5 (or BOTH in satellites p u6)
  have hnot_both5 : ¬(t1 ∈ satellites p u5 ∧ t2 ∈ satellites p u5) := by
    rintro ⟨h1, h2⟩
    have hsub : ({v0, t1, t2} : Team) ⊆ satellites p u5 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [ht1_ne0.symm, ht2_ne0.symm]),
        Finset.card_pair ht12] at hc
    omega
  have hnot_both6 : ¬(t1 ∈ satellites p u6 ∧ t2 ∈ satellites p u6) := by
    rintro ⟨h1, h2⟩
    have hsub : ({v0, t1, t2} : Team) ⊆ satellites p u6 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [ht1_ne0.symm, ht2_ne0.symm]),
        Finset.card_pair ht12] at hc
    omega
  -- Pick v1 ∈ satellites p u6 \ satellites p u5 and v2 ∈ satellites p u5 \ satellites p u6
  have ht1_cov : t1 ∈ satellites p u5 ∨ t1 ∈ satellites p u6 :=
    Finset.mem_union.mp (htips_cover ▸ ht1_tip)
  have ht2_cov : t2 ∈ satellites p u5 ∨ t2 ∈ satellites p u6 :=
    Finset.mem_union.mp (htips_cover ▸ ht2_tip)
  obtain ⟨v1, v2, hv12, hv1_ne0, hv2_ne0, hv1_6, hv1_n5, hv2_5, hv2_n6⟩ :
      ∃ v1 v2, v1 ≠ v2 ∧ v1 ≠ v0 ∧ v2 ≠ v0 ∧
        v1 ∈ satellites p u6 ∧ v1 ∉ satellites p u5 ∧
        v2 ∈ satellites p u5 ∧ v2 ∉ satellites p u6 := by
    rcases ht1_cov with h15 | h16
    · have h1n6 : t1 ∉ satellites p u6 := fun h16 => hnot_both t1 ht1_tip ht1_ne0 ⟨h15, h16⟩
      have h2n5 : t2 ∉ satellites p u5 := fun h25 => hnot_both5 ⟨h15, h25⟩
      have h26 : t2 ∈ satellites p u6 := ht2_cov.resolve_left h2n5
      exact ⟨t2, t1, ht12.symm, ht2_ne0, ht1_ne0, h26, h2n5, h15, h1n6⟩
    · have h1n5 : t1 ∉ satellites p u5 := fun h15 => hnot_both t1 ht1_tip ht1_ne0 ⟨h15, h16⟩
      have h2n6 : t2 ∉ satellites p u6 := fun h26 => hnot_both6 ⟨h16, h26⟩
      have h25 : t2 ∈ satellites p u5 := ht2_cov.resolve_right h2n6
      exact ⟨t1, t2, ht12, ht1_ne0, ht2_ne0, h16, h1n5, h25, h2n6⟩
  have hv1_tip : v1 ∈ tips p := (satellite_iff.mp hv1_6).2
  have hv2_tip : v2 ∈ tips p := (satellite_iff.mp hv2_5).2
  -- Step 3: mates v3 (of v1 at u6) and v4 (of v2 at u5)
  obtain ⟨v3, hv3_6, hv3_nt, hfan1⟩ := h.mate hv1_6
  obtain ⟨v4, hv4_5, hv4_nt, hfan2⟩ := h.mate hv2_5
  have hv3_ne5 : v3 ≠ u5 := by
    rintro rfl
    exact hv1_n5 (satellite_iff.mpr ⟨(mem_fan.mp (by rw [hfan1]; simp)).flip, hv1_tip⟩)
  have hv4_ne6 : v4 ≠ u6 := by
    rintro rfl
    exact hv2_n6 (satellite_iff.mpr ⟨(mem_fan.mp (by rw [hfan2]; simp)).flip, hv2_tip⟩)
  have hv3_mid : v3 ∈ mid := by simp [mid, hhigh, hv3_ne5, hv3_6.1.symm, hv3_nt]
  have hv4_mid : v4 ∈ mid := by simp [mid, hhigh, hv4_5.1.symm, hv4_ne6, hv4_nt]
  -- Prove v3 ≠ v4!
  have hv34 : v3 ≠ v4 := by
    rintro rfl
    have hrem_mid : (mid.erase v3).card = 1 := by
      rw [Finset.card_erase_of_mem hv3_mid, hmid_card]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrem_mid
    have hw_mem : w ∈ mid.erase v3 := by rw [hw_eq]; simp
    have hw_mid : w ∈ mid := Finset.mem_of_mem_erase hw_mem
    have hw_ne3 : w ≠ v3 := Finset.ne_of_mem_erase hw_mem
    have hw_nt : w ∉ tips p := fun h0 => Finset.mem_compl.mp hw_mid (Finset.mem_union_right _ h0)
    have hw_nh : w ∉ high p := fun h0 => Finset.mem_compl.mp hw_mid (Finset.mem_union_left _ h0)
    have hw_ne5 : w ≠ u5 := fun e => hw_nh (e ▸ hu5)
    have hw_ne6 : w ≠ u6 := fun e => hw_nh (e ▸ hu6)
    have htips_eq : tips p = {v0, v1, v2} := by
      have hsub : ({v0, v1, v2} : Team) ⊆ tips p := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hsub (by
        rw [h.three_tips, Finset.card_insert_of_notMem (by simp [hv1_ne0.symm, hv2_ne0.symm]),
            Finset.card_pair hv12])).symm
    have hsub_w : fan p w ⊆ {v3, u5, u6} := by
      intro x hx
      have hxt : x ∉ tips p := by
        rw [htips_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (hx0 | hx1 | hx2)
        · have : w ∈ fan p v0 := symmetry.mp (hx0 ▸ hx)
          rw [hfan0] at this; simp [hw_ne5, hw_ne6] at this
        · have : w ∈ fan p v1 := symmetry.mp (hx1 ▸ hx)
          rw [hfan1] at this; simp [hw_ne6, hw_ne3] at this
        · have : w ∈ fan p v2 := symmetry.mp (hx2 ▸ hx)
          rw [hfan2] at this; simp [hw_ne5, hw_ne3] at this
      by_cases hxh : x ∈ high p
      · rw [hhigh] at hxh; simp only [Finset.mem_insert, Finset.mem_singleton] at hxh
        rcases hxh with rfl | rfl <;> simp
      · have hx_mid : x ∈ mid := Finset.mem_compl.mpr (by simp [hxh, hxt])
        by_cases hx3 : x = v3
        · simp [hx3]
        · have : x ∈ mid.erase v3 := Finset.mem_erase.mpr ⟨hx3, hx_mid⟩
          rw [hw_eq, Finset.mem_singleton] at this
          exact (no_self p w (this ▸ hx)).elim
    have hcard_w : ({v3, u5, u6} : Team).card = 3 := by
      simp [hv3_ne5, hv3_6.1.symm, h56]
    have hfan_w : fan p w = {v3, u5, u6} :=
      Finset.eq_of_subset_of_card_le hsub_w (by rw [fan_card, h.deg_mid hw_nt hw_nh, hcard_w])
    have hw_5 : w ∈ fan p u5 := symmetry.mp (by rw [hfan_w]; simp)
    have hsub5 : ({v0, v2, v3, w, u6} : Team) ⊆ fan p u5 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact mem_fan.mpr (satellite_iff.mp hv0_5).1
      · exact mem_fan.mpr (satellite_iff.mp hv2_5).1
      · exact mem_fan.mpr hv4_5
      · exact hw_5
      · exact mem_fan.mpr hlink56
    have hv0_ne3 : v0 ≠ v3 := fun e => hv3_nt (e ▸ hv0_tip)
    have hv0_new : v0 ≠ w := fun e => hw_nt (e ▸ hv0_tip)
    have hv0_ne6 : v0 ≠ u6 := fun e => htip6 (e ▸ hv0_tip)
    have hv2_ne3 : v2 ≠ v3 := fun e => hv3_nt (e ▸ hv2_tip)
    have hv2_new : v2 ≠ w := fun e => hw_nt (e ▸ hv2_tip)
    have hv2_ne6 : v2 ≠ u6 := fun e => htip6 (e ▸ hv2_tip)
    have hc5 := Finset.card_le_card hsub5
    rw [fan_card, hdeg5] at hc5
    have hc5' : ({v0, v2, v3, w, u6} : Team).card = 5 := by
      simp [hv2_ne0.symm, hv0_ne3, hv0_new, hv0_ne6, hv2_ne3, hv2_new, hv2_ne6, hw_ne3.symm,
            hv3_6.1.symm, hw_ne6]
    omega
  -- Step 4: Determine all 7 neighborhoods and package `TenFrame`!
  have hv0_ne5 : v0 ≠ u5 := fun e => htip5 (e ▸ hv0_tip)
  have hv0_ne6 : v0 ≠ u6 := fun e => htip6 (e ▸ hv0_tip)
  have hv1_ne5 : v1 ≠ u5 := fun e => htip5 (e ▸ hv1_tip)
  have hv1_ne6 : v1 ≠ u6 := fun e => htip6 (e ▸ hv1_tip)
  have hv2_ne5 : v2 ≠ u5 := fun e => htip5 (e ▸ hv2_tip)
  have hv2_ne6 : v2 ≠ u6 := fun e => htip6 (e ▸ hv2_tip)
  have hv0_ne3 : v0 ≠ v3 := fun e => hv3_nt (e ▸ hv0_tip)
  have hv0_ne4 : v0 ≠ v4 := fun e => hv4_nt (e ▸ hv0_tip)
  have hv1_ne3 : v1 ≠ v3 := fun e => hv3_nt (e ▸ hv1_tip)
  have hv1_ne4 : v1 ≠ v4 := fun e => hv4_nt (e ▸ hv1_tip)
  have hv2_ne3 : v2 ≠ v3 := fun e => hv3_nt (e ▸ hv2_tip)
  have hv2_ne4 : v2 ≠ v4 := fun e => hv4_nt (e ▸ hv2_tip)
  have hv3_ne6 : v3 ≠ u6 := hv3_6.1.symm
  have hv4_ne5 : v4 ≠ u5 := hv4_5.1.symm
  have hfan5 : fan p u5 = {v0, v2, v4, u6} := by
    have hsub : ({v0, v2, v4, u6} : Team) ⊆ fan p u5 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_fan.mpr (satellite_iff.mp hv0_5).1
      · exact mem_fan.mpr (satellite_iff.mp hv2_5).1
      · exact mem_fan.mpr hv4_5
      · exact mem_fan.mpr hlink56
    have hc : ({v0, v2, v4, u6} : Team).card = 4 := by
      simp [hv2_ne0.symm, hv0_ne4, hv0_ne6, hv2_ne4, hv2_ne6, hv4_ne6]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [fan_card, hdeg5, hc])).symm
  have hfan6 : fan p u6 = {v0, v1, v3, u5} := by
    have hsub : ({v0, v1, v3, u5} : Team) ⊆ fan p u6 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_fan.mpr (satellite_iff.mp hv0_6).1
      · exact mem_fan.mpr (satellite_iff.mp hv1_6).1
      · exact mem_fan.mpr hv3_6
      · exact mem_fan.mpr hlink56.flip
    have hc : ({v0, v1, v3, u5} : Team).card = 4 := by
      simp [hv1_ne0.symm, hv0_ne3, hv0_ne5, hv1_ne3, hv1_ne5, hv3_ne5]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [fan_card, hdeg6, hc])).symm
  have hall_univ : ({v0, v1, v2, v3, v4, u5, u6} : Team) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [hv1_ne0.symm, hv2_ne0.symm, hv0_ne3, hv0_ne4, hv0_ne5, hv0_ne6,
          hv12, hv1_ne3, hv1_ne4, hv1_ne5, hv1_ne6,
          hv2_ne3, hv2_ne4, hv2_ne5, hv2_ne6,
          hv34, hv3_ne5, hv3_ne6, hv4_ne5, hv4_ne6, h56]
  have hv3_nh : v3 ∉ high p := fun h0 => Finset.mem_compl.mp hv3_mid (Finset.mem_union_left _ h0)
  have hv4_nh : v4 ∉ high p := fun h0 => Finset.mem_compl.mp hv4_mid (Finset.mem_union_left _ h0)
  have hfan3 : fan p v3 = {v1, v4, u6} := by
    have hsub : fan p v3 ⊆ {v1, v4, u6} := by
      intro x hx
      have hmem : x ∈ ({v0, v1, v2, v3, v4, u5, u6} : Team) := by rw [hall_univ]; exact Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hx0 | hx1 | hx2 | hx3 | hx4 | hx5 | hx6
      · have : v3 ∈ fan p v0 := symmetry.mp (hx0 ▸ hx)
        rw [hfan0] at this; simp [hv3_ne5, hv3_ne6] at this
      · simp [hx1]
      · have : v3 ∈ fan p v2 := symmetry.mp (hx2 ▸ hx)
        rw [hfan2] at this; simp [hv3_ne5, hv34] at this
      · exact (no_self p v3 (hx3 ▸ hx)).elim
      · simp [hx4]
      · have : v3 ∈ fan p u5 := symmetry.mp (hx5 ▸ hx)
        rw [hfan5] at this; simp [hv0_ne3.symm, hv2_ne3.symm, hv34, hv3_ne6] at this
      · simp [hx6]
    have hc : ({v1, v4, u6} : Team).card = 3 := by simp [hv1_ne4, hv1_ne6, hv4_ne6]
    exact Finset.eq_of_subset_of_card_le hsub (by rw [fan_card, h.deg_mid hv3_nt hv3_nh, hc])
  have hlink34 : Link p v3 v4 := mem_fan.mp (by rw [hfan3]; simp)
  have hfan4 : fan p v4 = {v2, v3, u5} := by
    have hsub : ({v2, v3, u5} : Team) ⊆ fan p v4 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact symmetry.mp (by rw [hfan2]; simp)
      · exact mem_fan.mpr hlink34.flip
      · exact mem_fan.mpr hv4_5.flip
    have hc : ({v2, v3, u5} : Team).card = 3 := by simp [hv2_ne3, hv2_ne5, hv3_ne5]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [fan_card, h.deg_mid hv4_nt hv4_nh, hc])).symm
  -- Build bijection `v : Fin 7 ≃ Player`
  let vf : Fin 7 → Player := ![v0, v1, v2, v3, v4, u5, u6]
  have hvinj : Function.Injective vf := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [vf, hv1_ne0, hv1_ne0.symm, hv2_ne0, hv2_ne0.symm,
      hv0_ne3, hv0_ne3.symm, hv0_ne4, hv0_ne4.symm, hv0_ne5, hv0_ne5.symm, hv0_ne6, hv0_ne6.symm,
      hv12, hv12.symm, hv1_ne3, hv1_ne3.symm, hv1_ne4, hv1_ne4.symm, hv1_ne5, hv1_ne5.symm,
      hv1_ne6, hv1_ne6.symm, hv2_ne3, hv2_ne3.symm, hv2_ne4, hv2_ne4.symm, hv2_ne5, hv2_ne5.symm,
      hv2_ne6, hv2_ne6.symm, hv34, hv34.symm, hv3_ne5, hv3_ne5.symm, hv3_ne6, hv3_ne6.symm,
      hv4_ne5, hv4_ne5.symm, hv4_ne6, hv4_ne6.symm, h56, h56.symm] at hab ⊢
  let ve : Fin 7 ≃ Player := Equiv.ofBijective vf ((Fintype.bijective_iff_injective_and_card vf).mpr ⟨hvinj, rfl⟩)
  let ef : Fin 10 → Axis := fun k => spoke (ve (tenPairs k).1) (ve (tenPairs k).2)
  have h13 : Link p v1 v3 := mem_fan.mp (by rw [hfan1]; simp)
  have h24 : Link p v2 v4 := mem_fan.mp (by rw [hfan2]; simp)
  have he0 : ef 0 = spoke v0 u5 := rfl
  have he1 : ef 1 = spoke v0 u6 := rfl
  have he2 : ef 2 = spoke v1 v3 := rfl
  have he3 : ef 3 = spoke v1 u6 := rfl
  have he4 : ef 4 = spoke v2 v4 := rfl
  have he5 : ef 5 = spoke v2 u5 := rfl
  have he6 : ef 6 = spoke v3 v4 := rfl
  have he7 : ef 7 = spoke v3 u6 := rfl
  have he8 : ef 8 = spoke v4 u5 := rfl
  have he9 : ef 9 = spoke u5 u6 := rfl
  have hlive : ∀ k : Fin 10, ef k ∈ live p := fun k => by
    fin_cases k
    · exact (satellite_iff.mp hv0_5).1.flip.2
    · exact (satellite_iff.mp hv0_6).1.flip.2
    · exact h13.2
    · exact (satellite_iff.mp hv1_6).1.flip.2
    · exact h24.2
    · exact (satellite_iff.mp hv2_5).1.flip.2
    · exact hlink34.2
    · exact hv3_6.flip.2
    · exact hv4_5.flip.2
    · exact hlink56.2
  have hinj_e : Function.Injective ef := by
    intro a b hab
    have hval : (ef a).val = (ef b).val := congrArg Subtype.val hab
    have hpa : (tenPairs a).1 ≠ (tenPairs a).2 := by fin_cases a <;> decide
    have hpb : (tenPairs b).1 ≠ (tenPairs b).2 := by fin_cases b <;> decide
    have hva : (ef a).val = {ve (tenPairs a).1, ve (tenPairs a).2} := by
      simp [ef, spoke, hpa]
    have hvb : (ef b).val = {ve (tenPairs b).1, ve (tenPairs b).2} := by
      simp [ef, spoke, hpb]
    rw [hva, hvb] at hval
    have h1 : ve (tenPairs a).1 ∈ ({ve (tenPairs b).1, ve (tenPairs b).2} : Team) := by
      rw [← hval]; simp
    have h2 : ve (tenPairs a).2 ∈ ({ve (tenPairs b).1, ve (tenPairs b).2} : Team) := by
      rw [← hval]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, ve.injective.eq_iff] at h1 h2
    fin_cases a <;> fin_cases b <;> simp [tenPairs] at h1 h2 ⊢
  have hp0 : ports p (ve 0) = {ef 0, ef 1} := by
    change ports p v0 = _
    rw [ports_eq_of_fan hfan0, he0, he1]
    simp only [Finset.image_insert, Finset.image_singleton]
  have hp1 : ports p (ve 1) = {ef 2, ef 3} := by
    change ports p v1 = _
    rw [ports_eq_of_fan hfan1, he2, he3]
    simp only [Finset.image_insert, Finset.image_singleton, Finset.pair_comm]
  have hp2 : ports p (ve 2) = {ef 4, ef 5} := by
    change ports p v2 = _
    rw [ports_eq_of_fan hfan2, he4, he5]
    simp only [Finset.image_insert, Finset.image_singleton, Finset.pair_comm]
  have hp3 : ports p (ve 3) = {ef 2, ef 6, ef 7} := by
    change ports p v3 = _
    rw [ports_eq_of_fan hfan3, he2, he6, he7]
    simp only [Finset.image_insert, Finset.image_singleton, spoke_symm hv1_ne3]
  have hp4 : ports p (ve 4) = {ef 4, ef 6, ef 8} := by
    change ports p v4 = _
    rw [ports_eq_of_fan hfan4, he4, he6, he8]
    simp only [Finset.image_insert, Finset.image_singleton, spoke_symm hv2_ne4, spoke_symm hv34]
  have hp5 : ports p (ve 5) = {ef 0, ef 5, ef 8, ef 9} := by
    change ports p u5 = _
    rw [ports_eq_of_fan hfan5, he0, he5, he8, he9]
    simp only [Finset.image_insert, Finset.image_singleton, spoke_symm hv0_ne5, spoke_symm hv2_ne5, spoke_symm hv4_ne5]
  have hp6 : ports p (ve 6) = {ef 1, ef 3, ef 7, ef 9} := by
    change ports p u6 = _
    rw [ports_eq_of_fan hfan6, he1, he3, he7, he9]
    simp only [Finset.image_insert, Finset.image_singleton, spoke_symm hv0_ne6, spoke_symm hv1_ne6, spoke_symm hv3_ne6, spoke_symm h56]
  exact ⟨⟨ve, ef, fun _ => rfl, hlive, hinj_e, hp0, hp1, hp2, hp3, hp4, hp5, hp6⟩⟩

end Conditions
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenGraph
