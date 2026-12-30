import OddSelector
import OddCount
namespace OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse
open TriMatch SevenEdge5
noncomputable section
variable {n k : ℕ} {S U : Finset (Fin n)} {p : Die n → I} {t : Table n}
  {a : I} {w : ℝ}

/-- A finite witness. Tests on proper subsets use the same biases and rows.
The global optimum does not occur in this definition. -/
def Obstruction (n : ℕ) (c : ℝ) :=
  ∃ (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (a : I) (k : ℕ),
    Admissible t ∧ n=S.card+2*k ∧ 5≤S.card ∧
    Joined p S ∧ Expands p S ∧ DenseOn p S ∧ terminal p t S ∧
    S.card+9≤2*(liveIn p S).card ∧ (S.card=5 → 8≤(liveIn p S).card) ∧
    Calibrated p t S k a ∧ IrreduciblePay p t S k a ∧ Tested p t S k a ∧
    c<floorPay p t S k a

theorem obstruction_iff (ho : Odd n) (hn : 5≤n)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w) :
    Obstruction n w ↔ ∃ f : Profile n, (∀ i, Measurable (f i)) ∧
      w<min (probAllHeads f) (probAllTails f) := by
  constructor
  · rintro ⟨p,t,S,a,k,_,hk,_,_,_,_,_,_,_,_,_,_,hg⟩
    obtain ⟨f,hf,h1,h2⟩ := SignedPair.realize p t a k hk
    exact ⟨f,hf,by rw [h1,h2]; exact hg⟩
  rintro ⟨f,hf,h⟩
  have hv : w<value n := h.trans_le (le_csSup (payoffs_bounded n) ⟨f,hf,rfl⟩)
  obtain ⟨p,t,S,a,k,ht,hk,he,hm,hg,hc⟩ := select (n:=n) (by omega)
  have hh := hv.trans_eq he.symm
  have hx := expansion hm (hall ho hn hk hw hh)
  exact ⟨p,t,S,a,k,ht,hk,witness_card_ge_five ho hn p t hk a hw hh,connected ho hk hm,
    hx,fun _ => min_degree hx,no_pair hm,nine_excess ho hn hk hw hh,
    fun h5 => (five_liveIn_ge_eight ho hn p t hk h5 a hw hh).2.2,hc,hm,hg,hh⟩

theorem fixed_odd (ho : Odd n) (hn : 5≤n)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w) :
    IsGreatest (groupPairsValues ((n-3)/2)) (value n) ↔ ¬Obstruction n w := by
  rw [obstruction_iff ho hn hw]
  obtain ⟨x,hx,hb,he⟩ := benchmark_max ((n-3)/2) (by omega)
  rw [hw.unique he,remaining_iff ho hn hx hb]
  push Not
  rfl

theorem all_odd :
    (∀ n : ℕ, Odd n → 5 ≤ n → IsGreatest (groupPairsValues ((n-3)/2)) (value n)) ↔
    ∀ n : ℕ, Odd n → 5 ≤ n → ∀ w, IsGreatest (groupPairsValues ((n-3)/2)) w →
      ¬Obstruction n w := by
  constructor
  · exact fun h n ho hn _ hw => (fixed_odd ho hn hw).mp (h n ho hn)
  intro h n ho hn
  obtain ⟨x,_,_,hw⟩ := benchmark_max ((n-3)/2) (by omega)
  exact (fixed_odd ho hn hw).mpr (h n ho hn _ hw)
end
end OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
