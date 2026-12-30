import RouteLaw

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
open Eight (Gate allBits address)
open Cell (Safe)

abbrev Perm := Equiv.Perm (Fin 8)
variable {d : ℕ} {v : Fin d → Fin 8} {σ : Perm} {b : Bool} {g : Gate} {r : Entry}

def restrict (v : Fin d → Fin 8) (m : ℕ) (j : Fin 8) :=
  (List.finRange d).any (fun i => v i == j && m.testBit i.val)

lemma restrict_key {j : Fin 8} (x : Seq 8) (h : ∃ i, v i=j) :
    restrict v (key (x ∘ v)) j=x j := by
  apply Bool.eq_iff_iff.mpr
  unfold restrict
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i,_,hi⟩
    simp only [Bool.and_eq_true,beq_iff_eq,key_bit,Function.comp_apply] at hi
    rw [←hi.1]
    exact hi.2
  intro hx
  obtain ⟨i,rfl⟩ := h
  exact ⟨i,List.mem_finRange _,by simp [key_bit,hx]⟩

def covered (v : Fin d → Fin 8) (σ : Perm) (g : Gate) :=
  g.inputs.all fun j => (List.finRange d).any fun i => v i == σ j

def checkAt (v : Fin d → Fin 8) (σ : Perm) (b : Bool) (g : Gate) (r : Entry) :=
  covered v σ g && (List.range (2^d)).all fun m =>
    let y := g.bit (fun j => turn b (restrict v m (σ j)))
    (!r.1.testBit m || y==turn b true) && (r.2.testBit m || y==turn b false)

lemma word_eq (h : covered v σ g=true) (x : Seq 8) :
    g.bit (fun j => turn b (restrict v (key (x ∘ v)) (σ j))) =
      g.bit (twist σ b x) := by
  have hv (j) (hj : j∈g.inputs) : ∃ i,v i=σ j := by
    obtain ⟨i,_,hi⟩ := List.any_eq_true.mp (List.all_eq_true.mp h j hj)
    exact ⟨i,beq_iff_eq.mp hi⟩
  have ha (l : List (Fin 8)) (hl : ∀ j ∈ l, ∃ i, v i=σ j) :
      address l (fun j => turn b (restrict v (key (x ∘ v)) (σ j))) =
        address l (twist σ b x) := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [address,address,restrict_key x (hl j List.mem_cons_self),
        ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))]
      rfl
  exact congrArg (Nat.testBit g.table) (ha g.inputs hv)

theorem checkAt_sound (h : checkAt v σ b g r=true) (x : Seq 8) :
    (r.1.testBit (key (x ∘ v))=true → g.bit (twist σ b x)=turn b true) ∧
    (r.2.testBit (key (x ∘ v))=false → g.bit (twist σ b x)=turn b false) := by
  simp only [checkAt,Bool.and_eq_true] at h
  have hm := List.all_eq_true.mp h.2 _ (List.mem_range.mpr (key_lt (x ∘ v)))
  rw [word_eq h.1] at hm
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true'] at hm
  exact ⟨fun e => hm.1.resolve_left (by simp [e]),fun e => hm.2.resolve_left (by simp [e])⟩

variable {L : Layout} {R : Rows} {G : List Gate}

def checkRows (L : Layout) (R : Rows) (G : List Gate) (σ : Perm) (b : Bool) :=
  G.all fun g => (List.finRange 5).any fun i => checkAt (L.pos i) σ b g (R i)

theorem checkRows_sound (h : checkRows L R G σ b=true) : FromList L R G σ b := by
  constructor
  · intro x hx
    apply List.all_eq_true.mpr
    intro g hg
    obtain ⟨i,_,h0⟩ := List.any_eq_true.mp (List.all_eq_true.mp h g hg)
    exact beq_iff_eq.mpr ((checkAt_sound h0 x).1 (hx i))
  intro y hy
  apply List.all_eq_true.mpr
  intro g hg
  obtain ⟨i,_,h0⟩ := List.any_eq_true.mp (List.all_eq_true.mp h g hg)
  exact beq_iff_eq.mpr ((checkAt_sound h0 y).2 (hy i))

def trial (L : Layout) (act : ℕ → Perm) (R : Rows) (tag : ℕ) :=
  checkRows L R (fetch (tag / 16)) (act ((tag / 2) % 8)) (tag.testBit 0)

theorem trial_sound {act : ℕ → Perm} {tag : ℕ} (h : trial L act R tag=true) :
    Safe (flag (GoodH L R)) (flag (GoodT L R)) :=
  apply_list (checkRows_sound h) (fetch_safe _)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
