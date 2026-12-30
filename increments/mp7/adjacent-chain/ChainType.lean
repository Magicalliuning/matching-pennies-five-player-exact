import ChainWire
import RowReplace

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Chain
open Profile
variable {ι : Type} {n : ℕ} {F G : Kernel ι} {e : ι → Die n}

theorem resolved (h : Each e (Pos F) (Pos G)) : Resolves e Finset.univ F G := by
  intro x y hx hy i _
  obtain ⟨d,hd,hx',hy'⟩ := h x y hx hy i
  exact ⟨d,hd,by simp [hx',hy']⟩

def Duet (H T : Roll ι → Prop) (a b : ι) (c : Bool) :=
  (∀ x,H x → x a=c ∧ x b=c) ∧ (∀ y,T y → y b=c → y a≠c)

theorem duet (H T : Roll ι → Prop) (a b : ι)
    (ho : Oriented H T ![a,b]) (ht : Tight H T ![a,b]) :
    (label H T b=1 ∧ Duet H T a b true) ∨
    (label H T b=2 ∧ Duet T H a b false) := by
  obtain ⟨r,hr,hc⟩ := Profile.select (by decide) ho ht
  have hh := hc.data 1
  change colour 2 r.1 r.2 1=label H T b at hh
  have k (x : Roll ι) : key (x ∘ ![a,b]) =
      (if x a then 1 else 0)+2*(if x b then 1 else 0) := by
    change (if x a then 1 else 0)+2*((if x b then 1 else 0)+2*0)=_
    simp
  have he : r=(8,8) ∨ r=(14,14) := by simpa [book] using hr
  rcases he with rfl|rfl
  · left
    refine ⟨hh.symm.trans (by decide),?_,?_⟩
    · intro x hx
      have h := hc.heads x hx
      rw [k] at h
      cases ha : x a <;> cases hb : x b <;> simp [ha,hb] at h ⊢ <;> revert h <;> decide
    intro y hy h1 h2
    have h := hc.tails y hy
    rw [k,h1,h2] at h
    exact (by decide : ¬ (8:ℕ).testBit (1+2*1)=false) h
  right
  refine ⟨hh.symm.trans (by decide),?_,?_⟩
  · intro x hx
    have h := hc.tails x hx
    rw [k] at h
    cases ha : x a <;> cases hb : x b <;> simp [ha,hb] at h ⊢ <;> revert h <;> decide
  intro y hy h1 h2
  have h := hc.heads y hy
  rw [k,h1,h2] at h
  exact (by decide : ¬ (14:ℕ).testBit (0+2*0)=true) h

variable (s : Three ι)

theorem types (h : Each e (Pos F) (Pos G)) {i j : Fin n}
    (hi : Incidence e i ![s.l,s.m]) (hj : Incidence e j ![s.r,s.m])
    (ht : Tight (Pos F) (Pos G) ![s.l,s.m]) (hu : Tight (Pos F) (Pos G) ![s.r,s.m]) :
    Rule s true F G ∨ Rule s false G F := by
  rcases duet _ _ _ _ (oriented_at h hi) ht with ⟨hm,h1,h2⟩|⟨hm,h1,h2⟩ <;>
    rcases duet _ _ _ _ (oriented_at h hj) hu with ⟨hm',h3,h4⟩|⟨hm',h3,h4⟩
  · exact .inl ⟨fun x hx => ⟨(h1 x hx).1,(h1 x hx).2,(h3 x hx).1⟩,
      fun y hy he => ⟨h2 y hy he,h4 y hy he⟩⟩
  · omega
  · omega
  exact .inr ⟨fun x hx => ⟨(h1 x hx).1,(h1 x hx).2,(h3 x hx).1⟩,
    fun y hy he => ⟨h2 y hy he,h4 y hy he⟩⟩

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Chain
