import StrictEntropy

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.StrictPair
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
open Information SignedPair
noncomputable section
variable {p u : Bias} {t g : Tab} {w : ℝ} {d e : Axis} {P Q : Roll → ℝ}

lemma omit_one (d e : Axis) : Sparse.Covers (insert d ((internal d.valᶜ).erase e)) := by
  intro i
  by_cases hi : i∈d.val
  · exact ⟨d,Finset.mem_insert_self _ _,hi⟩
  have hc : 1 < (d.valᶜ \ e.val).card := by
    have hh := Finset.le_card_sdiff e.val d.valᶜ
    rw [five,e.property] at hh
    omega
  obtain ⟨j,hj,hne⟩ := Finset.exists_mem_ne hc i
  obtain ⟨hj1,hj2⟩ := Finset.mem_sdiff.mp hj
  let f : Axis := ⟨{j,i},by simp [hne]⟩
  have hn : f≠e := fun he => hj2 (he ▸ (show j∈f.val by simp [f]))
  refine ⟨f, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
    ⟨hn, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩),by simp [f]⟩
  exact Finset.insert_subset hj1 (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hi))

theorem sparse_five (hd : 11≤(live p).card) (he : e∈internal d.valᶜ)
    (hu : e∉live u) : Fits p d u := by
  refine ⟨_,omit_one d e,?_,Finset.mem_insert_self _ _,fun a ha hl =>
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun hh => hu (hh ▸ hl),ha⟩)⟩
  have h := Finset.card_insert_le d ((internal d.valᶜ).erase e)
  rw [Finset.card_erase_of_mem he] at h
  have hh := ten d
  omega

theorem equality_graph (ht : Least p t (value 7) w) (hd : 11≤(live p).card)
    (g : Tab) (a : I) (h : value 7≤floorPay u g d.valᶜ 1 a) :
    (live p).card=11 ∧ internal d.valᶜ ⊆ live u := by
  constructor
  · by_contra hh
    exact (strict_cover ht (dense_fits (by omega) d u) g a).not_ge h
  intro e he
  by_contra hu
  exact (strict_cover ht (sparse_five hd he hu) g a).not_ge h

theorem equality_laws (ht : Least p t (value 7) w) (hd : 11≤(live p).card)
    (hp : Law P) (hq : Law Q) (hh : Information.Hits d.valᶜ P Q)
    (h : ∀ s∈Set.Ioo (0:ℝ) 1, Information.price P Q 1 s ≤ -Real.log (value 7)) :
    (live p).card=11 ∧ ∀ e∈internal d.valᶜ, ∀ b,
      0<Information.marginal P e b ∨ 0<Information.marginal Q e b := by
  obtain ⟨q,s,hs,he,hu,hv,h1,h2⟩ := choose_update hp hq (by decide : 0<1)
  obtain ⟨h3,h4⟩ := partial_decode hh
  have h5 := lower_face hp hu (decoder P) true h3 hs.1 1
  have h6 := lower_face hq hv (decoder P) false h4 (sub_pos.mpr hs.2) 1
  rw [h1] at h5
  rw [h2] at h6
  have hl : value 7≤Real.exp (-Information.price P Q 1 s) := by
    rw [←Real.log_le_iff_le_exp (positive 7)]
    linarith only [h s hs]
  obtain ⟨hc,hc'⟩ := equality_graph (u:=q) (d:=d) ht hd (decoder P) s
    (hl.trans (le_min h5 h6))
  refine ⟨hc,fun e he' b => ?_⟩
  obtain ⟨h7,h8⟩ := mem_live.mp (hc' he')
  have hz : 0<prob (q e) b := by
    cases b
    · exact sub_pos.mpr h8
    exact h7
  have heq : q=edgeBias hp hq s.property := funext fun j => Subtype.ext (he j)
  rw [heq,tilt_bit] at hz
  rcases (marginal_nn hp e b).eq_or_lt with ha|ha
  · rcases (marginal_nn hq e b).eq_or_lt with hb|hb
    · simp [mixLaw,Information.mix,←ha,←hb] at hz
    exact .inr hb
  exact .inl ha

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.StrictPair
