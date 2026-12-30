import SyncWitness
import OrderedTree
import BundleLift
import TeamEmbed

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Sync
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Ordered (Tree)
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : Bias} {t : Tab} {d e r : Axis} {w : ℝ}

def Project (p : Bias) (t : Tab) (d e : Axis) (u : ι → Axis)
    (H : Bool → Bundles.Kernel ι) :=
  (∀ b z, 0≤H b z) ∧
    ∀ b x, Wins t p b x → x d=x e → H b (x ∘ u)=1

variable {u : ι → Axis} {H : Bool → Bundles.Kernel ι}

omit [Fintype ι] [DecidableEq ι] in
lemma unchanged (he : ∀ j,u j≠e) (z : Roll) :
    join d e z ∘ u = z ∘ u := by
  funext j
  simp [join,he j]

omit [Fintype ι] [DecidableEq ι] in
lemma on_win (hh : Project p t d e u H) (he : ∀ j,u j≠e) (hne : d≠e)
    (z : Roll) (b : Bool) (hv : 0<restricted p t d e b z) : H b (z ∘ u)=1 := by
  rw [←unchanged (d:=d) he]
  exact hh.2 b _ (hit.mp hv) (by simp [join,hne])

theorem seven_blocked (h : Least p t (value 7) w) (hd : d∈live p) (he : e∈live p)
    (hne : d≠e) (hi : Function.Injective u) (hu : ∀ j,u j≠e)
    (hh : Project p t d e u H) : ¬Tree 7 Finset.univ (H true) (H false) := by
  intro hs
  obtain ⟨a,hb⟩ := both h hd he hne
  let q := Function.update p d a
  have h1 (b : Bool) : value 7 < Bundles.avg (q ∘ u) (H b) := by
    rw [←Bundles.image_average u hi q]
    exact (hb b).trans_le (Bundles.bound _ (at_most _ _ _ _ _) (fun _ => hh.1 _ _)
      (fun z _ hz => on_win hh hu hne z b hz))
  obtain ⟨p',t',h2,h3⟩ := Bundles.Ordered.run hs (q ∘ u)
  exact (lt_min ((h1 true).trans_le h2) ((h1 false).trans_le h3)).not_ge
    ((value_attained 7).2 ⟨(p',t'),rfl⟩)

lemma reduced_column (hr : Decodes t p r) (hre : r≠e)
    (hi : Function.Injective u) (hu : ∀ j,u j≠e) (hur : ∀ j,u j≠r)
    (hh : Project p t d e u H) (hne : d≠e) (q : Bias) (b : Bool) :
    avg q (restricted p t d e b) ≤ prob (q r) b * Bundles.avg (q ∘ u) (H b) := by
  have h0 : Bundles.Uses {r} (lamp r b) := by
    intro x y h
    simp [lamp,h r (Finset.mem_singleton_self _)]
  have h1 : Bundles.Uses (Finset.univ.image u) (fun x => H b (x ∘ u)) := by
    intro x y h
    exact congrArg (H b) (funext fun j => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have h2 : Disjoint ({r} : Finset Axis) (Finset.univ.image u) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact hur j (Finset.mem_singleton.mp hx)
  rw [←Bundles.image_average u hi q,← lamp_mass r b q]
  change Bundles.avg q _ ≤ Bundles.avg q (lamp r b)*_
  rw [←h0.indep h1 h2]
  apply Bundles.bound _ (at_most _ _ _ _ _)
  · exact fun z => mul_nonneg (lamp_range _ _ _).1 (hh.1 _ _)
  intro z _ hz
  have hv := hr b _ (hit.mp hz)
  simp only [join,Function.update_of_ne hre] at hv
  simp [on_win hh hu hne z b hz,lamp,hv]

theorem five_blocked (h : Least p t (value 7) w) (hd : d∈live p) (he : e∈live p)
    (hne : d≠e) (hr : Decodes t p r) (hre : r≠e)
    (hi : Function.Injective u) (hu : ∀ j,u j≠e) (hur : ∀ j,u j≠r)
    (hh : Project p t d e u H) : ¬Tree 5 Finset.univ (H true) (H false) := by
  intro hs
  obtain ⟨a,hb⟩ := both h hd he hne
  let q := Function.update p d a
  have h1 (b : Bool) : value 7 < prob (q r) b * Bundles.avg (q ∘ u) (H b) :=
    (hb b).trans_le (reduced_column hr hre hi hu hur hh hne q b)
  obtain ⟨p',t',h2,h3⟩ := Bundles.Ordered.run hs (q ∘ u)
  obtain ⟨p₁,t₁,S,hS,_,hc⟩ := OddKernel.embed_to_n (by decide : 5≤7) p' t'
  have hcol (b : Bool) : value 7 < prob (q r) b * SignedPair.col p₁ t₁ S b := by
    rw [hc]
    apply (h1 b).trans_le
    apply mul_le_mul_of_nonneg_left _ (prob_nonneg _ _)
    cases b
    · exact h3
    exact h2
  obtain ⟨f,hf,h4,h5⟩ := SignedPair.realize p₁ t₁ (q r) 1 (by omega : 7=S.card+2*1)
  have hg : value 7 < min (probAllHeads f) (probAllTails f) := by
    rw [h4,h5,pow_one,pow_one]
    exact lt_min (hcol true) (hcol false)
  exact hg.not_ge (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Sync
