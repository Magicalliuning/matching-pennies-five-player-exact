import LabelOrder

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Profile (Rows turn twist)
open Bundles.Masks (X Layout Idx Can Supports Present nine ten state reuse)
noncomputable section

variable {p : Bias} {t : Tab} {w : ℝ} {r : Axis} {L : Layout} {R : Rows}

theorem signed_cannot (h : Least p t (value 7) w) {D : Frame p r L}
    (hr : Decodes t p r) {c : Bool} (hm : Signed D t c R) : ¬Can L R := by
  rintro ⟨i,j,hi,hj,hn,hs⟩
  let σ : Equiv.Perm Idx := Equiv.refl _
  let F (b : Bool) (z : X) := Supports L R i j (turn c b) (twist σ c z)
  have hh : Sync.Project p t (D.e i) (D.e j) D.e F := by
    constructor
    · intro b z
      unfold F Supports Bundles.ind
      dsimp
      split <;> norm_num
    intro b x hx h1
    have eq : Bundles.Ordered.equal i j (x ∘ D.e)=x ∘ D.e := by
      unfold Bundles.Ordered.equal
      change Function.update (x ∘ D.e) j (x (D.e i))=_
      rw [h1]
      exact Function.update_eq_self _ _
    have hh := hm (turn c b) (invert c x) (side_iff.mpr hx)
    have hz : twist σ c (x ∘ D.e)=invert c x ∘ D.e := rfl
    have hu : Bundles.Ordered.equal i j (twist σ c (x ∘ D.e))=invert c x ∘ D.e := by
      rw [←Bundles.Quotient.glue_commutes]
      change twist σ c (Bundles.Ordered.equal i j (x ∘ D.e))=_
      rw [eq,hz]
    simp only [F,Supports,Function.comp_apply,Bundles.Masks.read_same,hu,hh,
      Bundles.ind,↓reduceIte]
  have heq (z : Roll) : Bundles.Ordered.equal i j (Sync.join (D.e i) (D.e j) z ∘ D.e) =
      Bundles.Ordered.equal i j (z ∘ D.e) := by
    funext k
    by_cases hk : k=j
    · simp [Bundles.Ordered.equal,hk,Sync.join,D.inj.ne hn]
    simp [Bundles.Ordered.equal,hk,Sync.join,D.inj.ne hk]
  have hat (b : Bool) (z : Roll) : F b (Sync.join (D.e i) (D.e j) z ∘ D.e) = F b (z ∘ D.e) := by
    unfold F Supports
    simp only [Bundles.Masks.read_same,Function.comp_apply,←Bundles.Quotient.glue_commutes]
    change Bundles.ind (Bundles.Masks.read _
      (twist σ c (Bundles.Ordered.equal i j (Sync.join (D.e i) (D.e j) z ∘ D.e))))=_
    rw [heq]
    rfl
  obtain ⟨a,hb⟩ := Sync.both h (D.liveAt _ hi) (D.liveAt _ hj) (D.inj.ne hn)
  let q := Function.update p (D.e i) a
  have h1 (b : Bool) : value 7 < prob (q r) b * Bundles.avg (q ∘ D.e) (F b) :=
    (hb b).trans_le (column_after hr (D.outside j).symm D.inj hat D.outside hh (D.inj.ne hn) q b)
  obtain ⟨p',t₀,hc₀⟩ := hs (Bundles.Quotient.transportBias σ c (q ∘ D.e))
  let t' := Bundles.Quotient.changeTable c t₀
  have hc (b : Bool) : Bundles.avg (q ∘ D.e) (F b) ≤ SignedPair.col p' t' Finset.univ b := by
    unfold t'
    rw [Bundles.Quotient.change_col]
    change Bundles.avg (q ∘ D.e) (Supports L R i j (turn c b) ∘ twist σ c) ≤ _
    rw [Bundles.Profile.twist_avg]
    exact hc₀ _
  obtain ⟨q',u,U,hU,_,ht⟩ := OddKernel.embed_to_n (by decide : 5≤7) p' t'
  have h2 (b : Bool) : value 7 < prob (q r) b * SignedPair.col q' u U b := by
    rw [ht]
    exact (h1 b).trans_le (mul_le_mul_of_nonneg_left (hc b) (prob_nonneg _ _))
  obtain ⟨f,hf,h4,h5⟩ := SignedPair.realize q' u (q r) 1 (by omega : 7=U.card+2*1)
  have hg : value 7 < min (probAllHeads f) (probAllTails f) := by
    rw [h4,h5,pow_one,pow_one]
    exact lt_min (h2 true) (h2 false)
  exact hg.not_ge (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
