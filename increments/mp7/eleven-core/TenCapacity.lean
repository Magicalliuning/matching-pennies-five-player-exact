import TenTips

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenGraph
open BinaryReduction BinaryReduction.Rigidity Wire
noncomputable section
variable {p : Bias} {i j k : Player}

def satellites (p : Bias) (i : Player) := fan p i ∩ tips p

lemma satellite_iff : j∈satellites p i ↔ Link p i j ∧ j∈tips p := by
  simp [satellites,mem_fan]

namespace Conditions
variable (h : Conditions p)
include h

lemma mate (hj : j∈satellites p i) :
    ∃ k, Link p i k ∧ k∉tips p ∧ fan p j={i,k} := by
  obtain ⟨hj,ht⟩ := satellite_iff.mp hj
  obtain ⟨k,hk,hi,hd⟩ := second_neighbor hj.flip (tip_mem.mp ht)
  have h0 := h.closed _ _ _ (tip_mem.mp ht) hj.flip hk hi
  refine ⟨k,h0,fun hu => h.tips_separate ht hu hk,?_⟩
  ext u
  rw [mem_fan,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · exact hd u
  rintro (rfl|rfl)
  · exact hj.flip
  exact hk

lemma different (hi : i∈tips p) (hj : j∈tips p) (he : fan p i=fan p j) : i=j := by
  by_contra hn
  have hc := h.wide i j hn (h.tips_separate hi hj)
  rw [he,Finset.union_idempotent,fan_card,tip_mem.mp hj] at hc
  omega

lemma twice (i : Player) : 2*(satellites p i).card ≤ (ports p i).card := by
  classical
  let S := satellites p i
  have h0 (j) (hj : j∈S) : ∃ k, Link p i k ∧ k∉tips p ∧ fan p j={i,k} := h.mate hj
  choose! f hf using h0
  have hin : Set.InjOn f (S : Set Player) := by
    intro j hj k hk he
    apply h.different (satellite_iff.mp hj).2 (satellite_iff.mp hk).2
    rw [(hf j hj).2.2,(hf k hk).2.2,he]
  have hsub : S ∪ S.image f⊆fan p i := by
    refine Finset.union_subset Finset.inter_subset_left ?_
    intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    exact mem_fan.mpr (hf k hk).1
  have hd : Disjoint S (S.image f) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
    exact (hf k hk).2.1 (satellite_iff.mp hx).2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd,Finset.card_image_of_injOn hin,fan_card] at hc
  simpa only [two_mul,S] using hc

lemma high_card_le : (high p).card≤2 := by
  have hx (i) (_ : i∈(Finset.univ : Team)) :
      (3:ℕ)+(if i∈high p then 1 else 0) ≤ slack p i := by
    split
    · next hi => exact (high_mem.mp hi).trans (degree_le i)
    exact h.slack_lower i
  have hh := Finset.sum_le_sum hx
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.card_univ,Fintype.card_fin,
    ←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one,h.slack_count] at hh
  have he : Finset.univ.filter (fun i => i∈high p)=high p := by ext;simp
  rw [he] at hh
  have hf := h.few
  omega

lemma single_high {u : Player} (hu : high p={u}) :
    (tips p).card=2 ∧ (ports p u).card=4 ∧ satellites p u=tips p := by
  have he : satellites p u=tips p := by
    ext i
    rw [satellite_iff]
    refine ⟨And.right,fun hi => ?_⟩
    obtain ⟨j,hj,hij⟩ := h.attach i hi
    rw [hu,Finset.mem_singleton] at hj
    subst j
    exact ⟨hij.flip,hi⟩
  have hd := h.twice u
  rw [he] at hd
  have ht := h.tip_lower
  have hu1 := h.one u
  have hu2 := degree_le (p:=p) u
  exact ⟨by omega,by omega,he⟩

omit h in
lemma symmetry {i j : Player} : i∈fan p j ↔ j∈fan p i :=
  ⟨fun h0 => mem_fan.mpr (mem_fan.mp h0).flip,fun h0 => mem_fan.mpr (mem_fan.mp h0).flip⟩

lemma high_from_two (hi : i∈high p) (hj : j∈high p) (hne : i≠j) :
    (tips p).card=3 ∧ (ports p i).card=4 ∧ (ports p j).card=4 := by
  have h0 := h.two hne
  have h1 := h.few
  have h2 := degree_le (p:=p) i
  have h3 := degree_le (p:=p) j
  have h4 := high_mem.mp hi
  have h5 := high_mem.mp hj
  omega

end Conditions
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenGraph
