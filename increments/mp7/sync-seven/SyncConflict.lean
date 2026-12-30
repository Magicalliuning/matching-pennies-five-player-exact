import SyncMix
import Rewire

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Sync
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ} {d e : Axis}

open Classical in
def restricted (p : Bias) (t : Tab) (d e : Axis) (b : Bool) (z : Roll) : ℝ :=
  if Wins t p b (join d e z) then 1 else 0

lemma at_most (p : Bias) (t : Tab) (d e : Axis) (b : Bool) (z : Roll) :
    restricted p t d e b z≤1 := by unfold restricted;split <;> norm_num

lemma hit {b : Bool} {z : Roll} :
    0<restricted p t d e b z ↔ Wins t p b (join d e z) := by
  unfold restricted
  split <;> simp_all

lemma joined_positive (hd : d∈live p) (he : e∈live p) (a : I)
    {z : Roll} (hz : 0<mass (Function.update p d a) z) :
    0<mass p (join d e z) := by
  apply support.mpr
  intro j
  by_cases h : j∈live p
  · obtain ⟨h1,h2⟩ := mem_live.mp h
    cases h3 : join d e z j <;> simp [prob,h1,sub_pos.mpr h2]
  have h1 : j≠d := fun h0 => h (h0.symm ▸ hd)
  have h2 : j≠e := fun h0 => h (h0.symm ▸ he)
  simpa only [Function.update_of_ne h1,join,Function.update_of_ne h2] using support.mp hz j

lemma column_le (hd : d∈live p) (he : e∈live p) (a : I) (b : Bool) (t : Tab) :
    avg (Function.update p d a) (win t b ∘ join d e) ≤
      avg (Function.update p d a) (restricted p t d e b) := by
  apply Bundles.bound (Function.update p d a)
  · intro z
    simp only [Function.comp_apply,win]
    exact Finset.prod_le_one (fun _ _ => (face_range _ _).1) (fun _ _ => (face_range _ _).2)
  · intro z
    unfold restricted
    split <;> norm_num
  intro z hz hv
  unfold restricted
  exact if_pos ⟨joined_positive hd he a hz,hv⟩

theorem both (h : Least p t (value 7) w) (hd : d∈live p) (he : e∈live p) (hne : d≠e) :
    ∃ a : I, ∀ b, value 7 < avg (Function.update p d a) (restricted p t d e b) := by
  obtain ⟨a,h1,h2⟩ := strict h hd he hne
  refine ⟨a,?_⟩
  intro b
  cases b
  · exact h2.trans_le (column_le hd he a false t)
  exact h1.trans_le (column_le hd he a true t)

/-- For every possible reassignment of the remaining binary inputs,
there are two opposite winners on the diagonal that the player cannot
distinguish using just those assigned inputs. -/
def Conflict (p : Bias) (t : Tab) (d e : Axis) (ρ : Axis → Axis) :=
  ∃ (x y : Roll) (i : Player), Wins t p true x ∧ Wins t p false y ∧
    x d=x e ∧ y d=y e ∧ ∀ j∈live p, j≠e → i∈(ρ j).val → x j=y j

theorem inevitable (h : Least p t (value 7) w) (hd : d∈live p) (he : e∈live p) (hne : d≠e)
    (ρ : Axis → Axis) : Conflict p t d e ρ := by
  obtain ⟨a,hb⟩ := both h hd he hne
  by_contra hn
  have hs : Bundles.Resolves ρ Finset.univ (restricted p t d e true) (restricted p t d e false) := by
    intro x y hx hy i _
    by_contra! h0
    refine hn ⟨join d e x,join d e y,i,hit.mp hx,hit.mp hy,by simp [join,hne],by simp [join,hne],?_⟩
    intro j _ hj hi
    simpa [join,hj] using h0 j hi
  obtain ⟨q,u,_,hh,ht⟩ := Bundles.rewire (Function.update p d a) hs (at_most _ _ _ _ _) (at_most _ _ _ _ _)
  have hu : value 7 < min (headPoly q u) (tailPoly q u) :=
    lt_min ((hb true).trans_le hh) ((hb false).trans_le ht)
  exact hu.not_ge ((value_attained 7).2 ⟨(q,u),rfl⟩)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Sync
