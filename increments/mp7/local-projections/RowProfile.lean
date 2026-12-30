import CellCases

/-! Upward and downward projections of the two positive supports. The
endpoints of an input read the same forced-colour data from these projections. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
noncomputable section
open Classical
variable {ι : Type} {d : ℕ}

abbrev Seq (d : ℕ) := Fin d → Bool
def Hit (x y : Roll ι) (e : ι) := x e=true ∧ y e=false

def Oriented (H T : Roll ι → Prop) (v : Fin d → ι) :=
  ∀ x y, H x → T y → ∃ j, Hit x y (v j)

def Tight (H T : Roll ι → Prop) (v : Fin d → ι) :=
  ∀ j, ∃ x y, H x ∧ T y ∧ ∀ l, l≠j → ¬Hit x y (v l)

def up (H : Roll ι → Prop) (v : Fin d → ι) (u : Seq d) : Bool :=
  decide (∃ x, H x ∧ ∀ j, x (v j)=true → u j=true)

def deny (T : Roll ι → Prop) (v : Fin d → ι) (u : Seq d) : Bool :=
  decide (∀ y, T y → ∃ j, u j=true ∧ y (v j)=false)

def Rising (f : Seq d → Bool) :=
  ∀ u w, (∀ j, u j=true → w j=true) → f u=true → f w=true

def Delta (h g : Seq d → Bool) :=
  ∀ i, ∃ z, h (Function.update z i true)=true ∧ g (Function.update z i false)=false

def Essential (f : Seq d → Bool) :=
  ∀ i, ∃ z, f (Function.update z i false) ≠ f (Function.update z i true)

def label (H T : Roll ι → Prop) (e : ι) : ℕ :=
  (if ∀ x, H x → x e=true then 1 else 0) +
    (if ∀ y, T y → y e=false then 2 else 0)

def off (i : Fin d) : Seq d := fun j => decide (j≠i)
def on (i : Fin d) : Seq d := fun j => decide (j=i)

def mark (h g : Seq d → Bool) (i : Fin d) : ℕ :=
  (if h (off i) then 0 else 1)+(if g (on i) then 2 else 0)

variable {H T : Roll ι → Prop} {v : Fin d → ι} {h g : Seq d → Bool}

theorem up_true {u : Seq d} : up H v u=true ↔ ∃ x, H x ∧ ∀ j, x (v j)=true → u j=true :=
  decide_eq_true_iff

theorem deny_true {u : Seq d} :
    deny T v u=true ↔ ∀ y, T y → ∃ j, u j=true ∧ y (v j)=false :=
  decide_eq_true_iff

theorem up_win {x : Roll ι} (hx : H x) : up H v (x ∘ v)=true :=
  up_true.mpr ⟨x,hx,fun _ => id⟩

theorem deny_win {y : Roll ι} (hy : T y) : deny T v (y ∘ v)=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨i,hi,hj⟩ := deny_true.mp h y hy
  exact (by decide : true ≠ false) (hi.symm.trans hj)

lemma up_rising : Rising (up H v) := by
  intro u w hw h
  obtain ⟨x,hx,he⟩ := up_true.mp h
  exact up_true.mpr ⟨x,hx,fun j h' => hw j (he j h')⟩

lemma deny_rising : Rising (deny T v) := by
  intro u w hw h
  apply deny_true.mpr
  intro y hy
  obtain ⟨j,h0,h1⟩ := deny_true.mp h y hy
  exact ⟨j,hw j h0,h1⟩

theorem separated (ho : Oriented H T v) (u : Seq d) :
    up H v u=true → deny T v u=true := by
  intro hu
  obtain ⟨x,hx,h1⟩ := up_true.mp hu
  apply deny_true.mpr
  intro y hy
  obtain ⟨i,h2,h3⟩ := ho x y hx hy
  exact ⟨i,h1 i h2,h3⟩

theorem variation (ht : Tight H T v) : Delta (up H v) (deny T v) := by
  intro i
  obtain ⟨x,y,hx,hy,h⟩ := ht i
  refine ⟨x ∘ v,up_true.mpr ⟨x,hx,?_⟩,?_⟩
  · intro j hj
    by_cases he : j=i
    · simp [he]
    simpa [he] using hj
  apply Bool.eq_false_iff.mpr
  intro hu
  obtain ⟨j,hj,hk⟩ := deny_true.mp hu y hy
  have he : j≠i := by rintro rfl; simp at hj
  exact h j he ⟨by simpa [he] using hj,hk⟩

lemma essential_both (hr : ∀ z, h z=true → g z=true) (hd : Delta h g) :
    Essential h ∧ Essential g := by
  constructor
  · intro i
    obtain ⟨x,hx,hy⟩ := hd i
    exact ⟨x,fun he => (by decide : true ≠ false) ((hr _ (he.trans hx)).symm.trans hy)⟩
  intro i
  obtain ⟨x,hx,hy⟩ := hd i
  exact ⟨x,fun he => (by decide : true ≠ false) ((hr _ hx).symm.trans (he.symm.trans hy))⟩

theorem agreement (H T : Roll ι → Prop) (v : Fin d → ι) (i : Fin d) :
    mark (up H v) (deny T v) i = label H T (v i) := by
  have hh : up H v (off i)=false ↔ ∀ x, H x → x (v i)=true := by
    rw [Bool.eq_false_iff]
    constructor
    · intro h x hx
      by_contra he
      exact h (up_true.mpr ⟨x,hx,fun j hj => decide_eq_true (by
        rintro rfl
        exact he hj)⟩)
    intro h e
    obtain ⟨x,hx,hv⟩ := up_true.mp e
    have hh := hv i (h x hx)
    simp [off] at hh
  have ht : deny T v (on i)=true ↔ ∀ y, T y → y (v i)=false := by
    rw [deny_true]
    constructor
    · intro h y hy
      obtain ⟨j,hj,hv⟩ := h y hy
      have he : j=i := of_decide_eq_true hj
      rwa [← he]
    intro h y hy
    exact ⟨i,by simp [on],h y hy⟩
  unfold mark label
  rw [←hh,←ht]
  cases up H v (off i) <;> simp

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
