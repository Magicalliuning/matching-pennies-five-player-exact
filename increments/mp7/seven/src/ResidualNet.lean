import ResidualGraph

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section

/-- The discrete variable ranges over Boolean tables on the six incident bits. -/
abbrev Choices := (i : Fin 7) → (SeenDie 7 i → Bool) → Bool

def table (g : Choices) : Tab := fun i z => if g i z then 1 else 0

variable {p : Bias} {t : Tab} {j w : ℝ}

lemma decode (h : Admissible t) : ∃ g, table g=t := by
  classical
  refine ⟨fun i z => decide (t i z=1),?_⟩
  funext i z
  rcases h.2 i z with h|h <;> simp [table,h]

/-- No call to the value function or to a global optimizer in this predicate.
The four auxiliary real variables in a tip test are fixed by the mass equations. -/
def TipPrices (p : Bias) (t : Tab) :=
  ∀ (r : Triangle) (b : Bool), Live p t r b →
    let x := prob (p r.d) b
    let y := prob (p r.f) b
    let B := back t p b r.teamᶜ
    x≤y → ∃ s h k τ : ℝ, 31/100<s ∧ s<1 ∧ 0<B ∧ 0<a r t p b b ∧
      y*s<h ∧ x*s<k ∧ h≤1 ∧ k≤1 ∧
      Channel.gauge p r b (u r t p b)=y*s*B ∧
      Channel.gauge p r b (v r t p b)=x*s*B ∧
      u r t p b b=h*B ∧ v r t p b b=k*B ∧
      τ*a r t p b b=averageT r t p b ∧
      headPoly p t=x*y*averageT r t p b ∧ headPoly p t=J x y s*B ∧
      Rebalance.Restrictions x y s h k τ

/-- Finite comparisons once the biases, the table and the multiplier are fixed.
Pair deviations are checked here just at Boolean tables and pinned inputs. -/
structure Network (p : Bias) (t : Tab) (w : ℝ) : Prop where
  corner : CornerTest p t (headPoly p t) w
  pair : ∀ (d : Axis) (g : Choices), Outside d t (table g) →
    ∀ b, dual (table g) w (pin p d b) ≤ headPoly p t
  pivot : Pivots p t
  small : headPoly p t≤3/40
  adjacent : Adjacent p t
  uncovered : ∀ r : Triangle, ¬r.Covers t p
  alone : ∀ d∈live p, ∀ i∈d.val, AloneAt t p i d
  isolated : ∀ d, Decodes t p d → Isolated p d
  projection : ∀ z, 0 < mass p z → ∀ b i, Compatible t p b i z →
    (∀ a ∈ ports p i, Forces t p a b → z a=b) → Appears t p b i z
  fixed : ∀ d∈live p, ∀ b, Forces t p d b →
    (1-side w b)*avg p (raw t (!b) d.valᶜ)=headPoly p t
  wide : WideCuts p
  separated : SeparatedTips p
  independent : ∀ S, Apart p S → S.card≤3
  edges : 8≤(live p).card
  large : short p=∅ → 10≤(live p).card
  colours : ColorTips p t
  hard : HardTips p t
  tall : TallTip p t
  avoid : AvoidBox p t
  light : LightTips p t
  odds : SeparateOdds p t
  prices : TipPrices p t
  graph : WithTip p t ∨ PairFive p ∨ Dense p

lemma prices_of (h : Least p t (value 7) w) (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j)
    (hv : headScore 2 j (pairBias j)<value 7) : TipPrices p t := by
  intro r b H
  dsimp only
  intro ho
  obtain ⟨s,h₀,k,τ,S,hr,R⟩ := h.screened hj he hv r b H ho
  obtain ⟨_,e⟩ := S.entry
  obtain ⟨h1,h2⟩ := H.interval h hj he hv S.base e ho
  obtain ⟨hh,hk,hh',hk'⟩ := S.extreme
  exact ⟨s,h₀,k,τ,h1,h2,S.base.bpos,S.base.apos.trans S.above,
    hh,hk,hh',hk',S.base.bright,S.base.dull,S.ha,S.hb,hr,
    h.balancedH.trans S.base.front,h.balancedH.trans S.base.back,R⟩

theorem of_least (h : Least p t (value 7) w) (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j)
    (hv : headScore 2 j (pairBias j)<value 7) : Network p t w := by
  have C := h.core_cases hj he hv
  have T := remaining_tip h hj he hv
  have A := h.tall_tip hj he hv
  have R := h.separate_odds hj he hv
  refine ⟨?_,?_,h.pivots,h.balancedH.trans_le C.old.small,C.hits,C.old.uncovered,
    C.old.alone,C.old.isolated,C.old.projection,?_,C.wide,C.separated,C.small,C.degree,
    C.large,T,h.hard_tips hj he hv,A,h.avoid_box hj he hv,fun _ _ H => Extreme.cap_mean H h,
    R,prices_of h hj he hv,graph h C.wide T A R⟩
  · rw [h.balancedH];exact h.test
  · intro d g hu b
    rw [h.balancedH]
    exact h.pair_any hu (fun e hh => Function.update_of_ne hh _ _)
  intro d hd b hb
  rw [h.balancedH];exact C.old.fixed d hd b hb

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
