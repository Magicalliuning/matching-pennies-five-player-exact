import OMAReductions.R_matching_pennies_pairwise_shared_dice_R1

/-!
# Pair deletion by the two near-unanimity masses

Credit: @Magicalliuning (Liuning Peng), developed with OpenAI Codex.
Based on the measurable reduction, bundling, three-player frontier and
pair mean of @MonMothma1ABY, merged R1 (PR #381658). This reduction is
independent of the proposed R2. Game by Brice, Henzinger and Thejaswini,
refined question by @cole-dav, Lean statement by @cenyejinxi.

For each pair e, U e - P counts the outcomes where everyone outside
e reports Heads but the whole team does not. V e - Q is the analogous
Tails mass. If their product is at least P Q, there is a bias which
pays both columns of the full team after deleting e. Recompute the
test after each deletion and compression. No preservation of a second
pair's test is assumed.

Only terminal tables, failing the test on every pair, enter H1 and H2.
H1 has five remaining players, H2 at least seven. The detached pairs
can all use one bias. Thus the statements require a weighted bound
for every number of detached pairs, even in H1. The three-player
terminal case is discharged here. The two hypotheses remain open.

Related signed-moment formulation and order example:
https://github.com/Magicalliuning/matching-pennies-five-player-exact/tree/d1e2e4bd42c1fe6e2abc165748bffe54937e9c04/increments/mp7/signed-pairs
-/

namespace OMA.R_matching_pennies_pairwise_shared_dice_R3
open OMA.S_matching_pennies_pairwise_shared_dice
open OMA.R_matching_pennies_pairwise_shared_dice_R1
open Finset
open scoped Classical
noncomputable section

lemma share {P Q U V : ℝ} (hp : 0<P) (hq : 0<Q) (hu : 0<U) (hv : 0<V)
    (he : P*Q≤(U-P)*(V-Q)) :
    ∃ r∈Set.Icc (0:ℝ) 1, P≤U*r ∧ Q≤V*(1-r) := by
  have ha := hu
  have h1 : P<U := lt_of_mul_lt_mul_right (by linarith only [he,mul_pos ha hq] : P*V<U*V) hv.le
  refine ⟨P/U,⟨(div_pos hp ha).le,(div_le_one ha).mpr h1.le⟩,
    (mul_div_cancel₀ _ ha.ne').symm.le,?_⟩
  apply le_of_mul_le_mul_left _ ha
  linarith only [he,congrArg (fun t => t*V) (mul_div_cancel₀ P ha.ne')]

set_option maxHeartbeats 800000 in
lemma remove {n : ℕ} (hn : 2≤n) (p : Die (n+2) → ℝ)
    (g : Fin (n+2) → (Die (n+2) → Fin 2) → ℝ)
    (hp : ∀ d, p d∈Set.Icc (0:ℝ) 1)
    (hl : ∀ i x y, (∀ d : Die (n+2), i∈d.val → x d=y d) → g i x=g i y)
    (hg : ∀ i z, g i z=0 ∨ g i z=1)
    (e : Die (n+2)) :
    let mass := fun {E : Type} [Fintype E] (q : E → ℝ) (F : (E → Fin 2) → ℝ) =>
      ∑ z : E → Fin 2, (∏ d, if z d=0 then 1-q d else q d)*F z
    let U := mass p fun z => ∏ i, if i∈e.val then 1 else g i z
    let V := mass p fun z => ∏ i, if i∈e.val then 1 else 1-g i z
    ∃ (q : Die n → ℝ) (f : Fin n → (Die n → Fin 2) → ℝ),
      (∀ d, q d∈Set.Icc (0:ℝ) 1) ∧
      (∀ i x y, (∀ d : Die n, i∈d.val → x d=y d) → f i x=f i y) ∧
      (∀ i z, f i z=0 ∨ f i z=1) ∧ (∀ i, Monotone (f i)) ∧
      U≤ mass q (fun z => ∏ i, f i z) ∧ V≤ mass q (fun z => ∏ i, (1-f i z)) := by
  obtain ⟨ι,u,_,_,hu,hι⟩ := DiceGlobal.relabel hn e
  let v := fun i : Fin n => g (ι i)
  obtain ⟨a,q,ha,hq,h₁,h₂⟩ := DiceGlobal.bundle_binary
    (V:=fun i : Fin n => fun d : Die (n+2) => ι i∈d.val)
    (W:=fun i : Fin n => fun d : Die n => i∈d.val)
    (p:=p) u hu v (fun i x y h => hl (ι i) x y h) (fun i => hg (ι i))
    ⟨fun d => (hp d).1,fun d => (hp d).2⟩
  have e1 : (fun z => ∏ i, if i∈e.val then 1 else g i z) =
      (fun z => ∏ i, v i z) := funext fun z => (hι (fun j => g j z)).symm
  have e2 : (fun z => ∏ i, if i∈e.val then 1 else 1-g i z) =
      (fun z => ∏ i, (1-v i z)) := funext fun z => (hι (fun j => 1-g j z)).symm
  refine ⟨q,a,fun d => ⟨hq.1 d,hq.2 d⟩,ha.1,ha.2.1,ha.2.2,?_,?_⟩
  · dsimp only
    simp only [congrFun e1]
    exact h₁
  dsimp only
  simp only [congrFun e2]
  exact h₂

lemma outside {n : ℕ} (p : Die n → ℝ) (g : Fin n → (Die n → Fin 2) → ℝ)
    (hp : ∀ d, p d∈Set.Icc (0:ℝ) 1) (hg : ∀ i z, g i z∈Set.Icc (0:ℝ) 1)
    (e : Die n) :
    let mass := fun {E : Type} [Fintype E] (q : E → ℝ) (F : (E → Fin 2) → ℝ) =>
      ∑ z : E → Fin 2, (∏ d, if z d=0 then 1-q d else q d)*F z
    mass p (fun z => ∏ i, g i z) ≤ mass p (fun z => ∏ i, if i∈e.val then 1 else g i z) := by
  apply Finset.sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left
  · apply Finset.prod_le_prod (fun i _ => (hg i z).1)
    intro i _
    split
    · exact (hg i z).2
    exact le_rfl
  apply Finset.prod_nonneg
  intro d _
  split
  · exact sub_nonneg.mpr (hp d).2
  exact (hp d).1

/-- Five surviving players, with any number k of detached pairs. -/
def H1 : Prop :=
  let mass := fun {E : Type} [Fintype E] (q : E → ℝ) (F : (E → Fin 2) → ℝ) =>
    ∑ z : E → Fin 2, (∏ d, if z d=0 then 1-q d else q d)*F z
  ∀ (k : ℕ) (r c : ℝ), r∈Set.Icc (0:ℝ) 1 → IsGreatest (groupPairsValues (1+k)) c →
  let n := 5
  ∀ (p : Die n → ℝ) (g : Fin n → (Die n → Fin 2) → ℝ),
    (∀ d, p d∈Set.Icc (0:ℝ) 1) →
    (∀ i x y, (∀ d : Die n, i∈d.val → x d=y d) → g i x=g i y) →
    (∀ i z, g i z=0 ∨ g i z=1) → (∀ i, Monotone (g i)) →
    let P := mass p fun z => ∏ i, g i z
    let Q := mass p fun z => ∏ i, (1-g i z)
    0<P → 0<Q → 8*((278:ℝ)/1000)^2≤2^n*P*Q →
    let U := fun e : Die n => mass p fun z => ∏ i, if i∈e.val then 1 else g i z
    let V := fun e : Die n => mass p fun z => ∏ i, if i∈e.val then 1 else 1-g i z
    (∀ e, (U e-P)*(V e-Q)<P*Q) →
    min (P*r^k) (Q*(1-r)^k) ≤ c

/-- At least seven surviving players and k detached pairs. -/
def H2 : Prop :=
  let mass := fun {E : Type} [Fintype E] (q : E → ℝ) (F : (E → Fin 2) → ℝ) =>
    ∑ z : E → Fin 2, (∏ d, if z d=0 then 1-q d else q d)*F z
  ∀ (m k : ℕ) (r c : ℝ), 2≤ m → r∈Set.Icc (0:ℝ) 1 → IsGreatest (groupPairsValues (m+k)) c →
  let n := 2*m+3
  ∀ (p : Die n → ℝ) (g : Fin n → (Die n → Fin 2) → ℝ),
    (∀ d, p d∈Set.Icc (0:ℝ) 1) →
    (∀ i x y, (∀ d : Die n, i∈d.val → x d=y d) → g i x=g i y) →
    (∀ i z, g i z=0 ∨ g i z=1) → (∀ i, Monotone (g i)) →
    let P := mass p fun z => ∏ i, g i z
    let Q := mass p fun z => ∏ i, (1-g i z)
    0<P → 0<Q → 8*((278:ℝ)/1000)^2≤2^n*P*Q →
    let U := fun e : Die n => mass p fun z => ∏ i, if i∈e.val then 1 else g i z
    let V := fun e : Die n => mass p fun z => ∏ i, if i∈e.val then 1 else 1-g i z
    (∀ e, (U e-P)*(V e-Q)<P*Q) →
    min (P*r^k) (Q*(1-r)^k) ≤ c

lemma base (k : ℕ) (_hk : 1≤k) (r c : ℝ)
    (hr : r∈Set.Icc (0:ℝ) 1) (hc : IsGreatest (groupPairsValues k) c) :
  let mass := fun {E : Type} [Fintype E] (q : E → ℝ) (F : (E → Fin 2) → ℝ) =>
    ∑ z : E → Fin 2, (∏ d, if z d=0 then 1-q d else q d)*F z
  let n := 3
  ∀ (p : Die n → ℝ) (g : Fin n → (Die n → Fin 2) → ℝ),
    (∀ d, p d∈Set.Icc (0:ℝ) 1) →
    (∀ i x y, (∀ d : Die n, i∈d.val → x d=y d) → g i x=g i y) →
    (∀ i z, g i z=0 ∨ g i z=1) → (∀ i, Monotone (g i)) →
    let P := mass p fun z => ∏ i, g i z
    let Q := mass p fun z => ∏ i, (1-g i z)
    0<P → 0<Q → 8*((278:ℝ)/1000)^2≤2^n*P*Q →
    min (P*r^k) (Q*(1-r)^k) ≤ c := by
  intro mass n p g hp hl hg hm P Q _ _ _
  obtain ⟨a,ha,t,_,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩ := DiceConnect.three (P:=P) (Q:=Q)
    ⟨p,g,hp,hl,hg,hm,rfl,rfl⟩
  · have hP : P≤(1-a)^3 := h₁.trans_eq (by change (1-a)^3*t^0=_;ring)
    have hQ : Q≤3*a^2-2*a^3 := h₂.trans_eq (by change (3*a^2-2*a^3)*(1-t)^0=_;ring)
    exact le_trans (min_le_min (mul_le_mul_of_nonneg_right hP (pow_nonneg hr.1 k))
      (mul_le_mul_of_nonneg_right hQ (pow_nonneg (sub_nonneg.mpr hr.2) k)))
      (hc.2 ⟨a,ha,r,hr,rfl⟩)
  have hP : Q≤(1-a)^3 := h₁.trans_eq (by change (1-a)^3*t^0=_;ring)
  have hQ : P≤3*a^2-2*a^3 := h₂.trans_eq (by change (3*a^2-2*a^3)*(1-t)^0=_;ring)
  rw [min_comm]
  refine le_trans (min_le_min (mul_le_mul_of_nonneg_right hP (pow_nonneg (sub_nonneg.mpr hr.2) k))
    (mul_le_mul_of_nonneg_right hQ (pow_nonneg hr.1 k))) (hc.2 ?_)
  exact ⟨a,ha,1-r,⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩,by rw [sub_sub_cancel]⟩

set_option maxHeartbeats 1000000 in
theorem descend (h₁ : H1) (h₂ : H2) (m k : ℕ) (hk : 1≤ m+k)
    (r c : ℝ) (hr : r∈Set.Icc (0:ℝ) 1) (hc : IsGreatest (groupPairsValues (m+k)) c) :
  let mass := fun {E : Type} [Fintype E] (q : E → ℝ) (F : (E → Fin 2) → ℝ) =>
    ∑ z : E → Fin 2, (∏ d, if z d=0 then 1-q d else q d)*F z
  let n := 2*m+3
  ∀ (p : Die n → ℝ) (g : Fin n → (Die n → Fin 2) → ℝ),
    (∀ d, p d∈Set.Icc (0:ℝ) 1) →
    (∀ i x y, (∀ d : Die n, i∈d.val → x d=y d) → g i x=g i y) →
    (∀ i z, g i z=0 ∨ g i z=1) → (∀ i, Monotone (g i)) →
    let P := mass p fun z => ∏ i, g i z
    let Q := mass p fun z => ∏ i, (1-g i z)
    0<P → 0<Q → 8*((278:ℝ)/1000)^2≤2^n*P*Q →
    min (P*r^k) (Q*(1-r)^k) ≤ c := by
  induction m generalizing k r with
  | zero =>
    rw [zero_add] at hk hc
    exact base k hk r c hr hc
  | succ m ih =>
    intro mass n p g hp hl hg hm P Q hP hQ hscore
    let U := fun e : Die n => mass p fun z => ∏ i, if i∈e.val then 1 else g i z
    let V := fun e : Die n => mass p fun z => ∏ i, if i∈e.val then 1 else 1-g i z
    by_cases terminal : ∀ e, (U e-P)*(V e-Q)<P*Q
    · cases m with
      | zero => exact h₁ k r c hr hc p g hp hl hg hm hP hQ hscore terminal
      | succ m => exact h₂ (m+1+1) k r c (by omega) hr hc p g hp hl hg hm hP hQ hscore terminal
    push Not at terminal
    obtain ⟨e,he⟩ := terminal
    have bound (i z) : g i z∈Set.Icc (0:ℝ) 1 := by rcases hg i z with h|h <;> rw [h] <;> norm_num
    have hu : P≤U e := outside p g hp bound e
    have hv : Q≤V e := outside p (fun i z => 1-g i z) hp
      (fun i z => ⟨sub_nonneg.mpr (bound i z).2,sub_le_self _ (bound i z).1⟩) e
    obtain ⟨t,ht,ha,hb⟩ := share hP hQ (hP.trans_le hu) (hQ.trans_le hv) he
    obtain ⟨q,f,hq,hf,hg',hm',hx,hy⟩ := remove (n:=2*m+3) (by omega) p g hp hl hg e
    let X := mass q fun z => ∏ i, f i z
    let Y := mass q fun z => ∏ i, (1-f i z)
    have hX : P≤X*t := ha.trans (mul_le_mul_of_nonneg_right hx ht.1)
    have hY : Q≤Y*(1-t) := hb.trans (mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr ht.2))
    have hx' : 0<X := (hP.trans_le hu).trans_le hx
    have hy' : 0<Y := (hQ.trans_le hv).trans_le hy
    obtain ⟨_,_,hnew⟩ := DiceStep.residual (n:=2*m+3) hscore hP.le hQ.le ht hX hY
    obtain ⟨a,hₐ,h₃,h₄⟩ := DiceStep.pair_mean k hr ht
    have hstep := ih (k+1) (by omega) a hₐ
      (by rwa [show m+(k+1)=m+1+k by omega]) q f hq hf hg' hm' hx' hy' hnew
    refine le_trans (min_le_min ?_ ?_) hstep
    · change P*r^k ≤ X*a^(k+1)
      linarith only [mul_le_mul_of_nonneg_right hX (pow_nonneg hr.1 k),
        mul_le_mul_of_nonneg_left h₃ hx'.le]
    change Q*(1-r)^k ≤ Y*(1-a)^(k+1)
    linarith only [mul_le_mul_of_nonneg_right hY (pow_nonneg (sub_nonneg.mpr hr.2) k),
      mul_le_mul_of_nonneg_left h₄ hy'.le]

theorem main : H1 → H2 → (∀ n : ℕ, Odd n → 5≤n →
    IsGreatest (groupPairsValues ((n-3)/2)) (value n)) := by
  intro h₁ h₂
  apply DicePrivate.sufficient
  intro m n hn hm c hc p g hp hl hg hu
  subst n
  by_contra! h
  obtain ⟨hP,hQ,hs⟩ := DiceConnect.competitive hc h
  have hc0 := (DicePenalty.ranked hc).1
  have hh := descend h₁ h₂ m 0 (by omega) 0 c (by norm_num) hc p g hp hl hg hu
    (hc0.trans (lt_min_iff.mp h).1) (hc0.trans (lt_min_iff.mp h).2) hs
  simp only [pow_zero,mul_one] at hh
  exact h.not_ge hh

end
end OMA.R_matching_pennies_pairwise_shared_dice_R3
