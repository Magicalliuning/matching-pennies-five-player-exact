import OddsResult

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ}

/-- A separate live pair, leaving a five-player graph of minimum degree three. -/
def PairFive (p : Bias) :=
  9≤(live p).card ∧ ∃ d : Axis, Isolated p d ∧ short p=d.val ∧
    ∀ i∈d.valᶜ, 3≤(ports p i).card

def Dense (p : Bias) :=
  11≤(live p).card ∧ ∀ i : Player, 3≤(ports p i).card

def WithTip (p : Bias) (t : Tab) :=
  ∃ (r : Triangle) (b : Bool), Live p t r b ∧
    prob (p r.d) b≤prob (p r.f) b ∧ 4≤(ports p r.j).card ∧
    26/25*(prob (p r.d) b/(1-prob (p r.d) b)) <
      prob (p r.f) b/(1-prob (p r.f) b)

lemma leaf_pair (ht : Least p t (value 7) w) (hw : WideCuts p) (hl : (short p).Nonempty) :
    ∃ d : Axis, Isolated p d ∧ short p=d.val := by
  obtain ⟨i,hi⟩ := hl
  obtain ⟨d,hd,hid⟩ := ht.incident i
  have hs : ports p i={d} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hd,hid⟩)
    rw [Finset.card_singleton]
    exact Nat.le_of_lt_succ (short_mem.mp hi)
  have hm : Decodes t p d := ht.leaf (i:=i) (fun e he he' =>
    Finset.mem_singleton.mp (hs ▸ (show e∈ports p i from Finset.mem_filter.mpr ⟨he,he'⟩)))
  have he := hm.isolated ht
  refine ⟨d,he,Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro j hj
    apply short_mem.mpr
    have h0 : ports p j ⊆ {d} := by
      intro f hf
      obtain ⟨hf,hj'⟩ := Finset.mem_filter.mp hf
      by_cases hh : d=f
      · exact Finset.mem_singleton.mpr hh.symm
      exact (Finset.disjoint_left.mp (he.2 _ hf hh) hj hj').elim
    exact lt_of_le_of_lt (Finset.card_le_card h0) (by simp)
  rw [d.property]
  exact short_count hw

lemma no_tips (ht : Least p t (value 7) w) (hw : WideCuts p)
    (hn : tips p=∅) : PairFive p ∨ Dense p := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => slack_min ht i)
  have h0 : (∑ _i : Player, (3:ℕ))=21 := by rw [Finset.sum_const];rfl
  rw [h0,slack_sum,hn,Finset.card_empty] at hh
  have hs := short_count hw
  have he (i : Player) (hi : i∉short p) : 3≤(ports p i).card := by
    have hn' : i∉tips p := by simp [hn]
    rw [short_mem] at hi
    rw [tip_mem] at hn'
    omega
  rcases (short p).eq_empty_or_nonempty with e|hl
  · rw [e,Finset.card_empty] at hh
    exact .inr ⟨by omega,fun i => he i (by simp [e])⟩
  obtain ⟨d,hd,hu⟩ := leaf_pair ht hw hl
  exact .inl ⟨by omega,d,hd,hu,fun i hi => he i (by rw [hu];exact Finset.mem_compl.mp hi)⟩

lemma graph (ht : Least p t (value 7) w) (hw : WideCuts p)
    (hc : ColorTips p t) (hh : TallTip p t) (ho : SeparateOdds p t) :
    WithTip p t ∨ PairFive p ∨ Dense p := by
  rcases (tips p).eq_empty_or_nonempty with hn|⟨i,hi⟩
  · exact .inr (no_tips ht hw hn)
  have ordered {r : Triangle} {b : Bool} (H : Live p t r b)
      (hle : prob (p r.d) b≤prob (p r.f) b) : WithTip p t :=
    ⟨r,b,H,hle,(hh r b H hle).1,ho r b H hle⟩
  obtain ⟨j,hj⟩ := neighbor ht i
  obtain ⟨k,hk,hne,htip⟩ := second_neighbor hj (tip_mem.mp hi)
  let r : Triangle := ⟨j,k,i,hne,hk.1.symm,hj.1⟩
  obtain ⟨hfree,b,hd,hf⟩ := hc r htip hj.2 hk.flip.2
  have H : Live p t r b := ⟨htip,hj.2,hk.flip.2,hfree,hd,hf⟩
  left
  rcases le_total (prob (p r.d) b) (prob (p r.f) b) with h|h
  · exact ordered H h
  obtain ⟨q,hq,hd,hf⟩ := H.flip
  exact ordered hq (by rwa [hd,hf])

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
