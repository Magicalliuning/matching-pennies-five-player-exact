import OrbitReturn
import MaskValue

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Masks (Idx Layout Tuple read assemble Weak)
open Bundles.Profile (turn twist twist_avg rev)
open OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Quotient (transportBias)
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ} {r : Axis} {L : Layout}

theorem pay {U : Tuple} (hr : Decodes t p r) (hp : Pattern p t r L U) :
    ∃ (q : Bundles.Bias Idx) (a : I),
     min (headPoly p t) (tailPoly p t) ≤
      min ((a:ℝ)*Bundles.avg q (Bundles.ind ∘ read (assemble L U.rows true)))
        ((1-(a:ℝ))*Bundles.avg q (Bundles.ind ∘ read (assemble L U.rows false))) := by
  obtain ⟨D,c,σ,b,_,hm⟩ := hp
  let P := transportBias (Equiv.refl Idx) c (p ∘ D.e)
  let q := transportBias σ b P
  let a := rev b (rev c (p r))
  let F := fun s => Bundles.ind ∘ read (assemble L U.rows s)
  have h0 (s : Bool) :
      winMass t s p ≤ prob a (turn b (turn c s))*Bundles.avg q (F (turn b (turn c s))) := by
    let J := F (turn b (turn c s)) ∘ twist σ b ∘ twist (Equiv.refl Idx) c
    have hu : Bundles.Uses {r} (lamp r s) := by
      intro x y h
      simp [lamp,h r (Finset.mem_singleton_self _)]
    have hv : Bundles.Uses (Finset.univ.image D.e) (fun x => J (x ∘ D.e)) := by
      intro x y h
      exact congrArg J (funext fun j => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    have hd : Disjoint ({r} : Finset Axis) (Finset.univ.image D.e) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      exact D.outside j (Finset.mem_singleton.mp hx)
    have he : Bundles.avg q (F (turn b (turn c s))) = Bundles.avg p (fun x => J (x ∘ D.e)) := by
      rw [Bundles.image_average D.e D.inj p J]
      unfold J
      rw [← Function.comp_assoc,twist_avg,twist_avg]
      rfl
    rw [he,show prob a (turn b (turn c s))=prob (p r) s by
      rw [show a=rev b (rev c (p r)) from rfl,Bundles.Profile.probability,Bundles.Profile.probability],
      ←lamp_mass r s p]
    change Bundles.avg p _ ≤ Bundles.avg p (lamp r s) * _
    rw [←hu.indep hv hd]
    apply Bundles.bound
    · intro x
      exact Finset.prod_le_one (fun _ _ => (face_range _ _).1) (fun _ _ => (face_range _ _).2)
    · intro x
      exact mul_nonneg (lamp_range _ _ _).1 (by
        change 0≤Bundles.ind _
        unfold Bundles.ind
        split <;> norm_num)
    intro x hx hy
    have h1 := hm s x ⟨hx,hy⟩
    have h2 := hr s x ⟨hx,hy⟩
    have h3 : J (x ∘ D.e) = 1 := if_pos h1
    simp [lamp,h2,h3]
  refine ⟨q,a,?_⟩
  have h1 := h0 true
  have h2 := h0 false
  cases b <;> cases c
  · exact min_le_min h1 h2
  · rw [min_comm]
    exact min_le_min h2 h1
  · rw [min_comm]
    exact min_le_min h2 h1
  exact min_le_min h1 h2

theorem escape_bound {U : Tuple} (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hp : Pattern p t r L U) (he : Weak L U) {v : ℝ}
    (hw : IsGreatest (groupPairsValues 2) v) : value 7≤v := by
  obtain ⟨q,a,h⟩ := pay (decoded ht hr) hp
  rw [ht.balancedH,ht.balancedT,min_self] at h
  exact h.trans (he q a v hw)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
