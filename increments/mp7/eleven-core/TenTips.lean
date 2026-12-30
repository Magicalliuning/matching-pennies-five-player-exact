import TenWitness

/-! The ten-edge, no-leaf case. Count high neighbours of degree-two
vertices before classifying the remaining graph. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenGraph
open BinaryReduction BinaryReduction.Rigidity Wire Channel
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ} {i j k : Player}

def high (p : Bias) := Finset.univ.filter fun i : Player => 4≤(ports p i).card

lemma high_mem : i∈high p ↔ 4≤(ports p i).card := by simp [high]

structure Conditions (p : Bias) : Prop where
  ten : (live p).card=10
  all : short p=∅
  separated : SeparatedTips p
  closed : ClosedTips p
  wide : WideCuts p
  few : (tips p).card≤3
  attach : ∀ i∈tips p,∃ j∈high p,Link p i j

theorem conditions (ht : Least p t (value 7) w)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (he : (live p).card=10) (hs : short p=∅) : Conditions p := by
  obtain ⟨x,hx,h0⟩ := root_exists
  have hv := (seven_lower (exact_max hx h0).1).lt_of_ne
    (fun h => hn (h ▸ exact_max hx h0))
  have hc := ht.core_cases hx h0 hv
  have hcolor := remaining_tip ht hx h0 hv
  have hh := ht.hard_tips hx h0 hv
  refine ⟨he,hs,hc.separated,hc.closed,hc.wide,tips_count ht hc.separated,?_⟩
  intro i hi
  obtain ⟨j,hj⟩ := neighbor ht i
  obtain ⟨k,hk,hne,htip⟩ := second_neighbor hj (tip_mem.mp hi)
  let r : Triangle := ⟨j,k,i,hne,hk.1.symm,hj.1⟩
  obtain ⟨hf,b,h1,h2⟩ := hcolor r htip hj.2 hk.flip.2
  have hL : Live p t r b := ⟨htip,hj.2,hk.flip.2,hf,h1,h2⟩
  rcases (hh _ _ hL).1 with h|h
  · exact ⟨k,high_mem.mpr h.1,hk⟩
  exact ⟨j,high_mem.mpr h.1,hj⟩

namespace Conditions
variable (h : Conditions p)

include h
lemma minimum (i : Player) : 2≤(ports p i).card := by
  by_contra! hn
  have hu := short_mem.mpr hn
  rw [h.all] at hu
  exact Finset.notMem_empty _ hu

lemma slack_lower (i : Player) : 3≤slack p i := by
  have := h.minimum i
  simp only [slack,h.all,Finset.notMem_empty,↓reduceIte,tip_mem]
  split <;> omega

lemma slack_count : ∑ i, slack p i=20+(tips p).card := by
  rw [slack_sum,h.ten,h.all,Finset.card_empty]

lemma one (i : Player) : slack p i+18≤20+(tips p).card := by
  have h0 := h.slack_count
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h0
  have h1 := Finset.sum_le_sum (s:=Finset.univ.erase i) (fun j _ => h.slack_lower j)
  rw [Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin] at h1
  omega

lemma two (hne : i≠j) : slack p i+slack p j+15≤20+(tips p).card := by
  have h0 := h.slack_count
  have hj : j∈(Finset.univ.erase i : Team) := by simp [hne.symm]
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i),←Finset.add_sum_erase _ _ hj] at h0
  have h1 := Finset.sum_le_sum (s:=(Finset.univ.erase i).erase j) (fun a _ => h.slack_lower a)
  rw [Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem hj,
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at h1
  omega

lemma three (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    slack p i+slack p j+slack p k+12≤20+(tips p).card := by
  have h0 := h.slack_count
  have hj : j∈(Finset.univ.erase i : Team) := by simp [hij.symm]
  have hk : k∈((Finset.univ.erase i).erase j : Team) := by simp [hik.symm,hjk.symm]
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i),←Finset.add_sum_erase _ _ hj,
    ←Finset.add_sum_erase _ _ hk] at h0
  have h1 := Finset.sum_le_sum (s:=((Finset.univ.erase i).erase j).erase k) (fun a _ => h.slack_lower a)
  rw [Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem hk,Finset.card_erase_of_mem hj,
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at h1
  omega

lemma tip_exists : (tips p).Nonempty := by
  have h0 := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h.slack_lower j)
  rw [h.slack_count,Finset.sum_const,smul_eq_mul,Finset.card_univ,Fintype.card_fin] at h0
  exact Finset.card_pos.mp (by omega)

omit h in
lemma degree_le (i : Player) : (ports p i).card≤slack p i := by
  unfold slack;omega

lemma high_exists : (high p).Nonempty := by
  obtain ⟨i,hi⟩ := h.tip_exists
  obtain ⟨j,hj,_⟩ := h.attach i hi
  exact ⟨j,hj⟩

lemma tip_lower : 2≤(tips p).card := by
  obtain ⟨i,hi⟩ := h.high_exists
  have hx := h.one i
  have ht := (high_mem.mp hi).trans (degree_le (p:=p) i)
  omega

lemma tips_separate (hi : i∈tips p) (hj : j∈tips p) : ¬Link p i j := by
  intro hv
  have hx := h.separated i j hv (tip_mem.mp hi)
  rw [tip_mem.mp hj] at hx
  omega

end Conditions
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenGraph
