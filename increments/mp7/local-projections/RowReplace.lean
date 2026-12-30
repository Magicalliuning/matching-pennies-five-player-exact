import RowSelect

/-! Tightness follows by rerouting one input. The other endpoint need only
have a second incident link. This step uses no monotonicity of the scores. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
open Cell (Safe)
variable {n : ℕ} {ι : Type}
abbrev Pos (F : Kernel ι) := fun x => 0 < F x

def Each (e : ι → Die n) (H T : Roll ι → Prop) :=
  ∀ x y, H x → T y → ∀ i : Fin n, ∃ j, i∈(e j).val ∧ Hit x y j

def Backup (e : ι → Die n) :=
  ∀ j, ∀ i∈(e j).val, ∃ l, j≠l ∧ ∀ m∈(e j).val, m≠i → m∈(e l).val

def Incidence (e : ι → Die n) (i : Fin n) {d : ℕ} (v : Fin d → ι) :=
  (∀ u w, v u=v w → u=w) ∧ (∀ j, i∈(e j).val ↔ ∃ l, v l=j)

theorem oriented_at {e : ι → Die n} {H T : Roll ι → Prop} {d : ℕ} {v : Fin d → ι}
    {i : Fin n} (ho : Each e H T) (hv : Incidence e i v) : Oriented H T v := by
  intro x y hx hy
  obtain ⟨j,hj,ht⟩ := ho x y hx hy i
  obtain ⟨l,rfl⟩ := (hv.2 j).mp hj
  exact ⟨l,ht⟩

theorem change_link [DecidableEq ι] {e : ι → Die n} {H T : Roll ι → Prop}
    (hb : Backup e) (ho : Each e H T) {d : ℕ} {i : Fin n} {v : Fin d → ι}
    (hv : Incidence e i v) (hn : ¬Tight H T v) :
    ∃ j l, j≠l ∧ Each (Function.update e j (e l)) H T := by
  classical
  unfold Tight at hn
  push Not at hn
  obtain ⟨k,hk⟩ := hn
  have hi : i∈(e (v k)).val := (hv.2 _).mpr ⟨k,rfl⟩
  obtain ⟨l,hl,hm⟩ := hb (v k) i hi
  refine ⟨v k,l,hl,?_⟩
  intro x y hx hy a
  by_cases ha : a=i
  · subst a
    obtain ⟨j,hj,h⟩ := hk x y hx hy
    have he : v j≠v k := fun eq => hj (hv.1 _ _ eq)
    exact ⟨v j,by rw [Function.update_of_ne he];exact (hv.2 _).mpr ⟨j,rfl⟩,h⟩
  obtain ⟨j,hj,h⟩ := ho x y hx hy a
  by_cases he : j=v k
  · subst j
    exact ⟨v k,by rw [Function.update_self];exact hm a hj ha,h⟩
  exact ⟨j,by rwa [Function.update_of_ne he],h⟩

variable {F G : Kernel (Fin 8)} {e : Fin 8 → Die 5}

theorem tight_at (hb : Backup e) (ho : Each e (Pos F) (Pos G))
    (hf : ∀ x, F x≤1) (hg : ∀ x, G x≤1) (hu : ¬Safe F G)
    {d : ℕ} {i : Fin 5} {v : Fin d → Fin 8} (hv : Incidence e i v) :
    Tight (Pos F) (Pos G) v := by
  by_contra h
  obtain ⟨j,l,hl,hm⟩ := change_link hb ho hv h
  apply hu
  intro p k a w hw
  refine rewire_five p (e:=Cell.replace e j l) ?_ hf hg a (Cell.seven e hl) hw
  intro x y hx hy m _
  obtain ⟨u,hu',hx',hy'⟩ := hm x y hx hy m
  exact ⟨u,hu',by simp [hx',hy']⟩

theorem row_choice (hb : Backup e) (ho : Each e (Pos F) (Pos G))
    (hf : ∀ x, F x≤1) (hg : ∀ x, G x≤1) (hu : ¬Safe F G)
    {d : ℕ} (hd : d=2 ∨ d=3 ∨ d=4)
    {i : Fin 5} {v : Fin d → Fin 8} (hv : Incidence e i v) :
    ∃ r∈book d, Covers (Pos F) (Pos G) v r :=
  select hd (oriented_at ho hv) (tight_at hb ho hf hg hu hv)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
