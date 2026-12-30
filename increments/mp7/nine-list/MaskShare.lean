import MaskReach

/-! A checked state can serve a whole class of inputs after both supports
are enlarged. The active set is the original layout minus the synchronized
coordinate. Unused bits are explicitly fixed in the covering state. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
open Profile (Rows turn twist)
open OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Quotient
  (State Refines Admits score transfer tree glue)
noncomputable section

def active (L : Layout) (j : Idx) := (Finset.univ.filter fun i => L.live i=true).erase j

def clear (L : Layout) (j : Idx) (x : X) := fun i => if i∈active L j then x i else false

def cap (L : Layout) (j : Idx) (H T : ℕ) : State Idx where
  active := active L j
  wins b x := read (if b then H else T) (clear L j x)
  reads b x y h := by
    apply congrArg (read _)
    funext i
    unfold clear
    split
    · next hi => exact h _ hi
    rfl

structure Bundle where
  i : Idx
  j : Idx
  H : ℕ
  T : ℕ
  P : Proof

def noOp (i : Idx) (H T : ℕ) := (pin i false H==H) && (pin i false T==T)

def check (L : Layout) (g : Bundle) :=
  L.live g.i && L.live g.j && (g.i != g.j) &&
    upward g.H && verify g.P g.H g.T &&
    (List.finRange 10).all (fun i => decide (i∈active L g.j) || noOp i g.H g.T)

def inside (A B : ℕ) := (A &&& B)==A

def fits (L : Layout) (g : Bundle) (r : Tuple) :=
  inside (same g.i g.j (assemble L r.rows true)) g.H &&
  inside (same g.i g.j (assemble L r.rows false)) g.T

variable {L : Layout} {g : Bundle} {r : Tuple}

lemma noOp_at (h : check L g=true) (i : Idx) (hi : i∉active L g.j)
    (b : Bool) (x : X) :
    read (if b then g.H else g.T) (Ordered.setBit i false x) =
      read (if b then g.H else g.T) x := by
  rw [check,Bool.and_eq_true] at h
  have hh := List.all_eq_true.mp h.2 i (List.mem_finRange i)
  simp only [decide_eq_false hi,Bool.false_or,noOp,Bool.and_eq_true,beq_iff_eq] at hh
  cases b
  · exact congrFun ((read_pin i false g.T).symm.trans (congrArg read hh.2)) x
  exact congrFun ((read_pin i false g.H).symm.trans (congrArg read hh.1)) x

theorem clear_ok (h : check L g=true) (b : Bool) (x : X) :
    (cap L g.j g.H g.T).wins b x=read (if b then g.H else g.T) x := by
  let U := active L g.j
  let fix (s : Finset Idx) : X := fun i => if i∈s then false else x i
  have he : clear L g.j x = fix Uᶜ := by
    funext i
    simp only [fix,U,clear,Finset.mem_compl]
    split <;> simp_all only
  change read _ (clear L g.j x)=_
  rw [he]
  have hk (s : Finset Idx) (hs : s⊆Uᶜ) :
      read (if b then g.H else g.T) (fix s)=read (if b then g.H else g.T) x := by
    induction s using Finset.induction_on with
    | empty => rw [show fix ∅=x by funext i;simp [fix]]
    | @insert i s _ ih =>
      have hn := Finset.mem_compl.mp (hs (Finset.mem_insert_self i s))
      have hu : fix (insert i s)=Ordered.setBit i false (fix s) := by
        funext j
        by_cases h0 : j=i
        · simp [fix,Ordered.setBit,h0]
        simp [fix,Ordered.setBit,h0]
      rw [hu,noOp_at h i hn]
      exact ih ((Finset.subset_insert _ _).trans hs)
  exact hk _ (Finset.Subset.refl _)

theorem cap_good (h : check L g=true) :
    Admits (cap L g.j g.H g.T) 5 := by
  have h0 := h
  simp only [check,Bool.and_eq_true] at h0
  have hp := sound h0.1.2 (mono_of_upward h0.1.1.2)
  apply tree
  have he (b : Bool) : Quotient.score (cap L g.j g.H g.T) b = ind ∘ read (if b then g.H else g.T) :=
    funext fun x => congrArg ind (clear_ok h b x)
  rw [he,he]
  exact hp

lemma inside_sound {H T : ℕ} (h : inside H T=true) {x : X} (hx : read H x=true) :
    read T x=true :=
  Profile.test_mono (beq_iff_eq.mp h) _ hx

theorem shared (s : Present L) (h : check L g=true) (hr : fits L g r=true) :
    Can L r.rows := by
  have h0 := h
  simp only [check,Bool.and_eq_true,bne_iff_ne] at h0
  obtain ⟨⟨⟨⟨⟨hi,hj⟩,hn⟩,_⟩,_⟩,_⟩ := h0
  have ha : g.i∈(state L r.rows s).active :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  have hb : g.j∈(state L r.rows s).active :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
  apply (can_iff s).mpr
  refine ⟨g.i,g.j,ha,hb,hn,transfer (σ:=Equiv.refl _) (c:=false) ?_ (cap_good h)⟩
  refine ⟨fun _ hi => hi,?_⟩
  intro b x hx
  rw [clear_ok h,show twist (Equiv.refl Idx) false x=x from rfl,
    show turn false b=b from rfl]
  have hz : read (same g.i g.j (assemble L r.rows b)) x=true := by
    rw [read_same]
    exact hx
  simp only [fits,Bool.and_eq_true] at hr
  cases b
  · exact inside_sound hr.2 hz
  exact inside_sound hr.1 hz

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
