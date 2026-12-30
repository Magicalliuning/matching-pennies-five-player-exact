import OddMinimal
import OddWeight

namespace OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse
noncomputable section
variable {n k : ℕ} {S U : Finset (Fin n)} {p : Die n → I} {t : Table n}
  {a : I} {w : ℝ}

def Achieves (n m : ℕ) :=
  ∃ (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (a : I) (k : ℕ),
    Admissible t ∧ S.card=m ∧ n=S.card+2*k ∧ value n ≤ floorPay p t S k a

theorem reaches (hn : 2≤n) : ∃ m, Achieves n m := by
  obtain ⟨⟨q,g⟩,he⟩ := (value_attained n).1
  obtain ⟨p,t,U,a,k,ht,hk,_,h1,h2⟩ := SignedPair.reduce hn (bprofile q g) (bprofile_meas _ _)
  rw [head_eq] at h1
  rw [tail_eq] at h2
  exact ⟨U.card,p,t,U,a,k,ht,rfl,hk,he.ge.trans (min_le_min h1 h2)⟩

theorem max_pay (p : Die n → I) (t : Table n) (a : I) (hk : n=S.card+2*k) :
    floorPay p t S k a ≤ value n := by
  obtain ⟨f,hf,h1,h2⟩ := SignedPair.realize p t a k hk
  have hv := le_csSup (payoffs_bounded n) (show min (probAllHeads f) (probAllTails f) ∈
    {w | ∃ f : Profile n, (∀ i, Measurable (f i)) ∧ w = min (probAllHeads f) (probAllTails f)}
    from ⟨f,hf,rfl⟩)
  rw [h1,h2] at hv
  exact hv

def Tested (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (k : ℕ) (a : I) :=
  ∀ U ⊆ S, ∀ r : ℕ, 0<r → U.card+2*r=S.card →
    let P := post p t U true
    let Q := post p t U false
    ∀ b∈Set.Ioo (0:ℝ) 1,
      floorPay p t U (k+r) b*Real.exp (gain (k+r) (gap p P Q b) (contrast P Q)) <
        floorPay p t S k a

theorem select (hn : 2≤n) :
    ∃ (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (a : I) (k : ℕ),
      Admissible t ∧ n=S.card+2*k ∧ floorPay p t S k a=value n ∧
      IrreduciblePay p t S k a ∧ Tested p t S k a ∧ Calibrated p t S k a := by
  classical
  have h := reaches hn
  obtain ⟨p,t,S,a,k,ht,hc,hk,hv⟩ := Nat.find_spec h
  have he := le_antisymm (max_pay p t a hk) hv
  have hmin {U : Finset (Fin n)} {r : ℕ} (hr : 0<r) (hU : U.card+2*r=S.card)
      (q : Die n → I) (b : I) : floorPay q t U (k+r) b < floorPay p t S k a := by
    rw [he]
    by_contra! hh
    exact Nat.find_min h (show U.card<Nat.find h by omega)
      ⟨q,t,U,b,k+r,ht,rfl,by omega,hh⟩
  refine ⟨p,t,S,a,k,ht,hk,he,fun _ _ _ hr hU b => hmin hr hU p b,?_,calibrate hn hk ht a hv⟩
  intro U hU r hr hT
  obtain ⟨hx,hy⟩ := positive_columns ((positive n).trans_le hv) a.property
  obtain ⟨q,b,_,_,hgain⟩ := improve_table (show 0<k+r by omega) ht
    (hx.trans_le (col_mono p t hU true)) (hy.trans_le (col_mono p t hU false))
  exact fun c hc' => (hgain c hc').trans_lt (hmin hr hT q b)

end
end OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
