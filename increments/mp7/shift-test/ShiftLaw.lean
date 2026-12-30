import RewireCheck

/-! Moving individual successes to a better orientation of two bits.
The two colour events may move different subsets of their successes. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles
open BinaryReduction (I)
open BinaryReduction.Rigidity (prob prob_nonneg)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def swap (i j : ι) : Equiv.Perm (Roll ι) where
  toFun x r := x (Equiv.swap i j r)
  invFun x r := x (Equiv.swap i j r)
  left_inv x := by funext r; simp
  right_inv x := by funext r; simp

omit [Fintype ι] in
lemma swap_twice (i j : ι) (x : Roll ι) : swap i j (swap i j x)=x := (swap i j).left_inv x

lemma move_mass {p : Bias ι} {i j : ι} (hp : (p j:ℝ)≤p i) (x : Roll ι)
    (hi : x i=false) (hj : x j=true) : mass p x≤mass p (swap i j x) := by
  have hn : i≠j := by rintro rfl; simp [hi] at hj
  let A := (Finset.univ.erase i).erase j
  have ha : 0≤∏ k∈A,prob (p k) (x k) := Finset.prod_nonneg fun _ _ => prob_nonneg _ _
  have h1 : swap i j x i=true := by simp [swap,hj]
  have h2 : swap i j x j=false := by simp [swap,hi]
  have he : ∏ k∈A,prob (p k) (swap i j x k)=∏ k∈A,prob (p k) (x k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    obtain ⟨hj',hi'⟩ := Finset.mem_erase.mp hk
    simp only [swap,Equiv.coe_fn_mk,Equiv.swap_apply_of_ne_of_ne
      (Finset.mem_erase.mp hi').1 hj']
  have fac (z : Roll ι) : mass p z=
      prob (p i) (z i)*prob (p j) (z j)*(∏ k∈A,prob (p k) (z k)) := by
    rw [mass,←Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ←Finset.mul_prod_erase _ _ (show j∈Finset.univ.erase i by simp [hn.symm]),←mul_assoc]
  rw [fac,fac,hi,hj,h1,h2,he]
  apply mul_le_mul_of_nonneg_right _ ha
  simp only [prob,Bool.false_eq_true,↓reduceIte]
  linarith only [hp]

def ind (b : Bool) : ℝ := if b then 1 else 0

lemma pair_compare (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (r s u v : Bool)
    (hr : r=true → u=true ∨ s=false ∧ v=true ∧ a≤b)
    (hs : s=true → v=true ∨ r=false ∧ u=true ∧ b≤a) :
    a*ind r+b*ind s ≤ a*ind u+b*ind v := by
  cases r <;> cases s <;> cases u <;> cases v <;>
    simp [ind] at hr hs ⊢ <;> linarith

def Moves (i j : ι) (H G : Roll ι → Bool) :=
  ∀ x, H x=true → G x=true ∨
    x i=false ∧ x j=true ∧ H (swap i j x)=false ∧ G (swap i j x)=true

theorem moves_le {p : Bias ι} {i j : ι} (hp : (p j:ℝ)≤p i)
    {H G : Roll ι → Bool} (hm : Moves i j H G) :
    avg p (fun z => ind (H z)) ≤ avg p (fun z => ind (G z)) := by
  have hf (x : Roll ι) (h : H x=true) :
      G x=true ∨ H (swap i j x)=false ∧ G (swap i j x)=true ∧
        mass p x≤mass p (swap i j x) := by
    rcases hm x h with h0|⟨hi,hj,h1,h2⟩
    · exact .inl h0
    exact .inr ⟨h1,h2,move_mass hp x hi hj⟩
  have hu (x : Roll ι) :
      mass p x * ind (H x)+mass p (swap i j x)*ind (H (swap i j x))≤
      mass p x * ind (G x)+mass p (swap i j x)*ind (G (swap i j x)) :=
    pair_compare _ _ (mass_good _ _) (mass_good _ _) _ _ _ _ (hf x)
      (by simpa only [swap_twice] using hf (swap i j x))
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => hu x)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    Equiv.sum_comp (swap i j) (fun x => mass p x*ind (H x)),
    Equiv.sum_comp (swap i j) (fun x => mass p x*ind (G x))] at he
  unfold avg
  linarith only [he]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles
