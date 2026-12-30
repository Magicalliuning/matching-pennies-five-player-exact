import MaskReuse

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Profile (Rows)
open Bundles.Masks (Layout Idx Can Supports Present nine ten state reuse)
noncomputable section

variable {p : Bias} {t : Tab} {w : ℝ} {r : Axis} {L : Layout} {R : Rows}

theorem cannot (h : Least p t (value 7) w) {D : Frame p r L}
    (hr : Decodes t p r) (hm : Matches D t R) : ¬Can L R := by
  rintro ⟨i,j,hi,hj,hn,hs⟩
  let F := Supports L R i j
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
    simp only [F,Supports,Function.comp_apply,Bundles.Masks.read_same,eq,hm b x hx,
      Bundles.ind,↓reduceIte]
  have heq (z : Roll) : Bundles.Ordered.equal i j (Sync.join (D.e i) (D.e j) z ∘ D.e) =
      Bundles.Ordered.equal i j (z ∘ D.e) := by
    funext k
    by_cases hk : k=j
    · simp [Bundles.Ordered.equal,hk,Sync.join,D.inj.ne hn]
    simp [Bundles.Ordered.equal,hk,Sync.join,D.inj.ne hk]
  have hat (b : Bool) (z : Roll) : F b (Sync.join (D.e i) (D.e j) z ∘ D.e) = F b (z ∘ D.e) := by
    simp only [F,Supports,Bundles.Masks.read_same,Function.comp_apply,heq]
  obtain ⟨a,hb⟩ := Sync.both h (D.liveAt _ hi) (D.liveAt _ hj) (D.inj.ne hn)
  let q := Function.update p (D.e i) a
  have h1 (b : Bool) : value 7 < prob (q r) b * Bundles.avg (q ∘ D.e) (F b) :=
    (hb b).trans_le (column_after hr (D.outside j).symm D.inj hat D.outside hh (D.inj.ne hn) q b)
  obtain ⟨p',t',hc⟩ := hs (q ∘ D.e)
  obtain ⟨q',u,U,hU,_,ht⟩ := OddKernel.embed_to_n (by decide : 5≤7) p' t'
  have h2 (b : Bool) : value 7 < prob (q r) b * SignedPair.col q' u U b := by
    rw [ht]
    exact (h1 b).trans_le (mul_le_mul_of_nonneg_left (hc b) (prob_nonneg _ _))
  obtain ⟨f,hf,h4,h5⟩ := SignedPair.realize q' u (q r) 1 (by omega : 7=U.card+2*1)
  have hg : value 7 < min (probAllHeads f) (probAllTails f) := by
    rw [h4,h5,pow_one,pow_one]
    exact lt_min (h2 true) (h2 false)
  exact hg.not_ge (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩)

/-- At a least optimum a matching tuple cannot be covered by even one
relabelled, possibly colour-reversed, certifiably escaping tuple. -/
theorem no_cover (h : Least p t (value 7) w) {D : Frame p r L}
    (hr : Decodes t p r) (hm : Matches D t R)
    {K : Layout} {U : Bundles.Masks.Tuple} {s : Present L} {u : Present K}
    {σ : Equiv.Perm Idx} {c : Bool}
    (he : Bundles.Masks.Escape K U) :
    ¬Bundles.Quotient.Refines σ c (state L R s) (state K U.rows u) :=
  fun hc => cannot h hr hm (reuse hc (Bundles.Masks.can_of_escape he))

def Outstanding (L : Layout) := ∃ R, Listed L R ∧ ¬Can L R

theorem paired (h : Least p t (value 7) w) (hp : TenCore.Paired p t) :
    (live p).card=10 ∧ Outstanding nine ∨ (live p).card=11 ∧ Outstanding ten := by
  obtain ⟨r,hr,_,h0⟩ := TenCore.paired_shapes hp
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by rw [r.property];decide : 0<r.val.card)
  have hd : Decodes t p r := by
    apply h.leaf (i:=i)
    intro d hd hdi
    by_contra hn
    exact Finset.disjoint_left.mp (hr.2 d hd (Ne.symm hn)) hi hdi
  rcases h0 with ⟨h10,d,hh⟩|⟨h11,hh⟩
  · obtain ⟨D⟩ := frame_nine hr hh
    obtain ⟨U,hU,hM⟩ := extract h D
    exact .inl ⟨h10,U,hU,cannot h hd hM⟩
  obtain ⟨D⟩ := frame_ten hr hh
  obtain ⟨U,hU,hM⟩ := extract h D
  exact .inr ⟨h11,U,hU,cannot h hd hM⟩

theorem remaining (h : Least p t (value 7) w)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7)) :
    (10≤(live p).card ∧ Wire.short p=∅ ∧ SignedPair.terminal p t Finset.univ) ∨
      (live p).card=10 ∧ Outstanding nine ∨ (live p).card=11 ∧ Outstanding ten := by
  rcases TenCore.branch h hn with hp|hd
  · exact .inr (paired h hp)
  exact .inl hd

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
