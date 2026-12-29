import StrictCover

namespace OMA.S_matching_pennies_pairwise_shared_dice.Information
open BinaryReduction BinaryReduction.Rigidity
noncomputable section
variable {n : ℕ} {P Q : Outcome n → ℝ} {u q : Die n → I}

theorem update_live (hp : Law P) (hq : Law Q) (ha : Supported P (mass u))
    (hb : Supported Q (mass u)) (s : I)
    (he : ∀ e, (q e:ℝ)=mix s (marginal P e true) (marginal Q e true)) :
    live q ⊆ live u := by
  have heq : q=edgeBias hp hq s.property := funext fun e => Subtype.ext (he e)
  intro e h
  have hu (b : Bool) (hh : 0<prob (q e) b) : 0<prob (u e) b := by
    rw [heq,tilt_bit] at hh
    rcases (marginal_nn hp e b).eq_or_lt with h1|h1
    · rcases (marginal_nn hq e b).eq_or_lt with h2|h2
      · simp [mixLaw,mix,←h1,←h2] at hh
      exact leg_support hq hb e b h2
    exact leg_support hp ha e b h1
  obtain ⟨h1,h2⟩ := mem_live.mp h
  exact mem_live.mpr ⟨hu true h1,sub_pos.mp (hu false (sub_pos.mpr h2))⟩
end
end OMA.S_matching_pennies_pairwise_shared_dice.Information

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.StrictPair
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
open Information SignedPair
noncomputable section
variable {p u : Bias} {t g : Tab} {w : ℝ} {d : Axis} {P Q : Roll → ℝ}

theorem strict_price (ht : Least p t (value 7) w) (h : Fits p d u)
    (hp : Law P) (hq : Law Q) (ha : Supported P (mass u)) (hb : Supported Q (mass u))
    (hh : Information.Hits d.valᶜ P Q) :
    ∃ s∈Set.Ioo (0:ℝ) 1, -Real.log (value 7)<Information.price P Q 1 s := by
  obtain ⟨q,s,hs,he,hu,hv,h1,h2⟩ := choose_update hp hq (by decide : 0<1)
  have hc := strict_cover ht (mono_fits h (update_live hp hq ha hb s he)) (decoder P) s
  obtain ⟨h3,h4⟩ := partial_decode hh
  have h5 := lower_face hp hu (decoder P) true h3 hs.1 1
  have h6 := lower_face hq hv (decoder P) false h4 (sub_pos.mpr hs.2) 1
  rw [h1] at h5
  rw [h2] at h6
  have hl := lt_of_le_of_lt (le_min h5 h6) hc
  have hz := (Real.lt_log_iff_exp_lt (positive 7)).mpr hl
  exact ⟨s,hs,by linarith only [hz]⟩

theorem strict_gain (ht : Least p t (value 7) w) (h : Fits p d u) (hg : Admissible g)
    (hx : 0<col u g d.valᶜ true) (hy : 0<col u g d.valᶜ false) :
    let P := post u g d.valᶜ true
    let Q := post u g d.valᶜ false
    ∀ r∈Set.Ioo (0:ℝ) 1,
      floorPay u g d.valᶜ 1 r * Real.exp (gain 1 (gap u P Q r) (contrast P Q)) < value 7 := by
  obtain ⟨q,s,_,he,hu⟩ := improve_table (by decide : 0<1) hg hx hy
  have hl := update_live (post_data hg hx).1 (post_data hg hy).1
    (post_data hg hx).2.1 (post_data hg hy).2.1 s he
  exact fun r hr => (hu r hr).trans_lt (strict_cover ht (mono_fits h hl) g s)

theorem dense_price (ht : Least p t (value 7) w) (hd : 12≤(live p).card)
    (hp : Law P) (hq : Law Q) (hh : Information.Hits d.valᶜ P Q) :
    ∃ s∈Set.Ioo (0:ℝ) 1, -Real.log (value 7)<Information.price P Q 1 s := by
  let u : Bias := fun _ => ⟨1/2,by norm_num,by norm_num⟩
  have ha (z : Roll) : 0<mass u z := by
    apply support.mpr
    intro e
    cases he : z e <;> norm_num [prob,u]
  exact strict_price ht (dense_fits hd d u) hp hq (fun z _ => ha z) (fun z _ => ha z) hh

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.StrictPair
