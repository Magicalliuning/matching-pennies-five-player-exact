import StarCost
namespace SharedDice.Universal
open OMA.S_matching_pennies_pairwise_shared_dice OMA.R_matching_pennies_pairwise_shared_dice_R1
open SharedDice.Certificate.Majority Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {p : Die n → ℝ} {f : Fin n → (Die n → Bit) → ℝ}

abbrev Other (i : Fin n) := {j : Fin n // j≠i}
def edge (i : Fin n) (j : Other i) : Die n := ⟨{i,j.val},by simp [j.property.symm]⟩
def valid (f : Fin n → (Die n → Bit) → ℝ) :=
  (∀ i x y, (∀ e : Die n, i∈e.val → x e=y e) → f i x=f i y) ∧
  (∀ i x, f i x=0 ∨ f i x=1) ∧ ∀ i, Monotone (f i)
def heads (p : Die n → ℝ) (f : Fin n → (Die n → Bit) → ℝ) :=
  ev p (fun x => ∏ i, f i x)
def tails (p : Die n → ℝ) (f : Fin n → (Die n → Bit) → ℝ) :=
  ev p (fun x => ∏ i, (1-f i x))

/-- A local majority on any three distinct incident signals with biases in
the closed middle third forces the normalized product below the odd-game
threshold, for every team size. No optimum or stationarity hypothesis. -/
theorem product (hp : p∈Set.Icc 0 1) (hf : valid f) (i : Fin n) (j k l : Other i)
    (hjk : j≠k) (hjl : j≠l) (hkl : k≠l)
    (hj : Mid (p (edge i j))) (hk : Mid (p (edge i k))) (hl : Mid (p (edge i l)))
    (h : ∀ x, f i x=vote (x (edge i j)) (x (edge i k)) (x (edge i l))) :
    2^n*heads p f*tails p f ≤ 615/1000 := by
  let modify := fun {J E : Type} (p : E → ℝ) (u : J → E) (i j k : J) =>
    fun l => if l∈({i,j,k}:Finset J) then skew (p (u l)) else p (u l)
  let c := modify p (edge i) j k l
  have cover {J : Type} (l i j k : J) (hl : l∈({i,j,k} : Finset J)) : l=i ∨ l=j ∨ l=k := by
    simpa only [mem_insert,mem_singleton] using hl
  have hc (a) : c a∈Set.Icc (0:ℝ) 1 := by
    unfold c modify
    split
    · next ha =>
      have hx : Mid (p (edge i a)) := by
        rcases cover a j k l ha with rfl|rfl|rfl <;> assumption
      exact ⟨(window hx).1.le,(window hx).2⟩
    exact ⟨hp.1 _,hp.2 _⟩
  have hi : Function.Injective (edge i) := DiceHub.wire_inj i
  have hA := triple_cost hp hi j k l hjk hjl hkl hj hk hl h 1
  have hB := triple_cost hp hi j k l hjk hjl hkl hj hk hl h 0
  have he := DiceHub.product_bound (p:=p) (g:=f) i hp hf (c:=c) hc
    (cap_nn (coin_mid 1 hj) (coin_mid 1 hk) (coin_mid 1 hl))
    (cap_nn (coin_mid 0 hj) (coin_mid 0 hk) (coin_mid 0 hl)) hA hB
  refine le_trans he ?_
  simpa only [coin,one_ne_zero,↓reduceIte] using both hj hk hl

/-- Every free three-input star is a majority. The witnesses in the
hypothesis may be taken from the two global winning sets. -/
lemma must_vote (hf : valid f) (i : Fin n) (j k l : Other i)
    (loc : ∀ x y, x (edge i j)=y (edge i j) → x (edge i k)=y (edge i k) →
      x (edge i l)=y (edge i l) → f i x=f i y)
    (free : ∀ d : Other i, d∈({j,k,l}:Finset (Other i)) →
      ∀ b : Bit, ∃ z, z (edge i d)=b ∧ f i z=1-(b:ℝ)) :
    ∀ x, f i x=vote (x (edge i j)) (x (edge i k)) (x (edge i l)) := by
  intro x
  have control (z : Die n → Bit) (h₁ : z (edge i j)≤x (edge i j))
      (h₂ : z (edge i k)≤x (edge i k)) (h₃ : z (edge i l)≤x (edge i l)) :
      f i z≤f i x := by
    have he : f i (z ⊓ x)=f i z :=
      loc _ _ (inf_eq_left.mpr h₁) (inf_eq_left.mpr h₂) (inf_eq_left.mpr h₃)
    exact he.ge.trans (hf.2.2 i (show z ⊓ x≤x from inf_le_right))
  have upper (z : Die n → Bit) (h₁ : x (edge i j)≤z (edge i j))
      (h₂ : x (edge i k)≤z (edge i k)) (h₃ : x (edge i l)≤z (edge i l)) :
      f i x≤f i z := by
    have he : f i (x ⊓ z)=f i x :=
      loc _ _ (inf_eq_left.mpr h₁) (inf_eq_left.mpr h₂) (inf_eq_left.mpr h₃)
    exact he.ge.trans (hf.2.2 i (show x ⊓ z≤z from inf_le_right))
  obtain ⟨a,ha,ha'⟩ := free j (by simp) 0
  obtain ⟨b,hb,hb'⟩ := free k (by simp) 0
  obtain ⟨c,hc,hc'⟩ := free l (by simp) 0
  obtain ⟨d,hd,hd'⟩ := free j (by simp) 1
  obtain ⟨e,he,he'⟩ := free k (by simp) 1
  obtain ⟨g,hg,hg'⟩ := free l (by simp) 1
  norm_num at ha' hb' hc' hd' he' hg'
  have lo : ∀ a b : Bit, a=0 → a≤b := by decide
  have hi : ∀ a b : Bit, b=1 → a≤b := by decide
  have dich : ∀ x : Bit, x=0 ∨ x=1 := by decide
  unfold vote
  split
  · next h =>
    have h1 : 1≤f i x := by
      rcases h with h|h|h
      · exact hc'.symm.trans_le (control c (hi _ _ h.1) (hi _ _ h.2) (lo _ _ hc))
      · exact ha'.symm.trans_le (control a (lo _ _ ha) (hi _ _ h.1) (hi _ _ h.2))
      exact hb'.symm.trans_le (control b (hi _ _ h.2) (lo _ _ hb) (hi _ _ h.1))
    exact (hf.2.1 i x).resolve_left (by linarith)
  next h =>
    have h0 : f i x≤0 := by
      by_cases h1 : x (edge i j)=1
      · have h2 := (dich (x (edge i k))).resolve_right (fun e => h (.inl ⟨h1,e⟩))
        have h3 := (dich (x (edge i l))).resolve_right (fun e => h (.inr (.inr ⟨e,h1⟩)))
        exact (upper d (hi _ _ hd) (lo _ _ h2) (lo _ _ h3)).trans_eq hd'
      have h1' := (dich _).resolve_right h1
      by_cases h2 : x (edge i k)=1
      · have h3 := (dich (x (edge i l))).resolve_right (fun e => h (.inr (.inl ⟨h2,e⟩)))
        exact (upper e (lo _ _ h1') (hi _ _ he) (lo _ _ h3)).trans_eq he'
      exact (upper g (lo _ _ h1') (lo _ _ ((dich _).resolve_right h2)) (hi _ _ hg)).trans_eq hg'
    exact (hf.2.1 i x).resolve_right (by linarith)

theorem free_star (hp : p∈Set.Icc 0 1) (hf : valid f) (i : Fin n) (j k l : Other i)
    (hjk : j≠k) (hjl : j≠l) (hkl : k≠l)
    (hj : Mid (p (edge i j))) (hk : Mid (p (edge i k))) (hl : Mid (p (edge i l)))
    (loc : ∀ x y, x (edge i j)=y (edge i j) → x (edge i k)=y (edge i k) →
      x (edge i l)=y (edge i l) → f i x=f i y)
    (free : ∀ d : Other i, d∈({j,k,l}:Finset (Other i)) →
      ∀ b : Bit, ∃ z, z (edge i d)=b ∧ f i z=1-(b:ℝ)) :
    2^n*heads p f*tails p f < 8*((278:ℝ)/1000)^2 :=
  (product hp hf i j k l hjk hjl hkl hj hk hl (must_vote hf i j k l loc free)).trans_lt (by norm_num)

end
end SharedDice.Universal
