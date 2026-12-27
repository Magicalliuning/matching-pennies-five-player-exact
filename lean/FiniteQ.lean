import Rational

/-!
A violation can be encoded by a rational comparison point, a rational bias
for each edge, and one finite Boolean decision table at each player.
There are no integrals or real-number fields in the predicate `RatBound`.
-/
namespace OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction

variable {n : ℕ}

abbrev QTable (n : ℕ) := (i : Fin n) → (SeenDie n i → Bool) → Bool

def qVal (b : Bool) : ℚ := if b then 1 else 0

def qMass (p : Die n → ℚ) (z : Outcome n) : ℚ :=
  ∏ d, if z d then p d else 1-p d

def qHeads (p : Die n → ℚ) (t : QTable n) : ℚ :=
  ∑ z : Outcome n, qMass p z * ∏ i, qVal (t i (fun d => z d.1))

def qTails (p : Die n → ℚ) (t : QTable n) : ℚ :=
  ∑ z : Outcome n, qMass p z * ∏ i, (1-qVal (t i (fun d => z d.1)))

def qBias (x : ℚ) := 2*x^2/(1+x)

def qCap (m : ℕ) (x : ℚ) :=
  max (x^3*(qBias x)^m) ((1-x)^2 * (1+2*x) * (1-qBias x)^m)

def RatBound (n : ℕ) : Prop :=
  ∀ (p : Die n → ℚ) (t : QTable n), (∀ i, Monotone (t i)) →
    (∀ d, 0 ≤ p d ∧ p d ≤ 1) →
    ∀ x : ℚ, 0 ≤ x → x ≤ 1 → min (qHeads p t) (qTails p t) ≤ qCap ((n-3)/2) x

def ofBit (b : Bool) : I := if b then 1 else 0

lemma ofBit_mono : Monotone ofBit := by
  intro a b h
  cases a <;> cases b <;> simp [ofBit] at h ⊢
  exact False.elim ((by decide : ¬ (true ≤ false)) h)

def realTab (t : QTable n) : Table n := fun i z => ofBit (t i z)

lemma admissible_realTab (t : QTable n) (h : ∀ i, Monotone (t i)) :
    Admissible (realTab t) := by
  refine ⟨fun i => ofBit_mono.comp (h i),fun i z => ?_⟩
  cases hs : t i z <;> simp [realTab,hs,ofBit]

lemma fromAdmissible {t : Table n} (h : Admissible t) :
    ∃ s : QTable n, (∀ i, Monotone (s i)) ∧ t = realTab s := by
  classical
  let s : QTable n := fun i z => if t i z = 1 then true else false
  refine ⟨s,?_,?_⟩
  · intro i u v huv
    by_cases h' : t i u = 1
    · have hv : t i v = 1 := le_antisymm (t i v).property.2 (h' ▸ h.1 i huv)
      simp [s,h',hv]
    · simp [s,h']
  · funext i z
    rcases h.2 i z with e | e <;> simp [s,e,realTab,ofBit]

lemma cast_mass (p : Die n → I) (q : Die n → ℚ)
    (hq : ∀ d, (p d : ℝ) = (q d : ℝ)) (z : Outcome n) :
    (qMass q z : ℝ) = mass p z := by
  unfold qMass mass
  rw [Rat.cast_prod]
  refine Finset.prod_congr rfl fun d _ => ?_
  cases h : z d <;> simp [hq]

lemma cast_ofBit (b : Bool) : (qVal b : ℝ) = (ofBit b : ℝ) := by
  cases b <;> simp [qVal,ofBit]

lemma cast_score (p : Die n → I) (q : Die n → ℚ)
    (hq : ∀ d, (p d : ℝ) = (q d : ℝ)) (s : QTable n) :
    ((min (qHeads q s) (qTails q s) : ℚ) : ℝ) = score (p,realTab s) := by
  change _ = min (headPoly p (realTab s)) (tailPoly p (realTab s))
  unfold qHeads qTails headPoly tailPoly realTab
  simp only [Rat.cast_min,Rat.cast_sum,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,
    Rat.cast_one,cast_mass p q hq,cast_ofBit]

lemma cast_cap (m : ℕ) (x : I) (r : ℚ) (hr : (x : ℝ) = (r : ℝ)) :
    (qCap m r : ℝ) = cap m x := by
  unfold qCap qBias cap headScore tailScore pairBias
  rw [hr]
  push_cast
  rfl

theorem ratBound_iff (hn : Odd n) (h5 : 5 ≤ n) :
    IsGreatest (groupPairsValues ((n-3)/2)) (value n) ↔ RatBound n := by
  rw [rational_iff hn h5]
  constructor
  · intro h q t ht hq r hr0 hr1
    let p : Die n → I := fun d =>
      ⟨(q d : ℝ),by exact_mod_cast (hq d).1,by exact_mod_cast (hq d).2⟩
    let x : I := ⟨(r:ℝ),by exact_mod_cast hr0,by exact_mod_cast hr1⟩
    have e := h p (realTab t) (admissible_realTab t ht) (fun d => ⟨q d,rfl⟩) x ⟨r,rfl⟩
    rw [← cast_score p q (fun _ => rfl) t,← cast_cap _ x r rfl] at e
    exact_mod_cast e
  · intro h p t ht hp x hx
    obtain ⟨s,hs,rfl⟩ := fromAdmissible ht
    choose q hq using hp
    obtain ⟨r,hr⟩ := hx
    have hr' := x.property
    rw [hr] at hr'
    have e : ∀ d, 0 ≤ q d ∧ q d ≤ 1 := by
      intro d
      have hh := (p d).property
      rw [hq d] at hh
      exact ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
    rw [← cast_score p q hq s,← cast_cap _ x r hr]
    exact_mod_cast h q s hs e r (by exact_mod_cast hr'.1) (by exact_mod_cast hr'.2)

#print axioms ratBound_iff

end OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction
