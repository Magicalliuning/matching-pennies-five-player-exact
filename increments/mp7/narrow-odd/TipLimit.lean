import TipReduce
import OddEquiv
namespace OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse
noncomputable section
variable {n k : ℕ} {p : Die n → I} {S : Finset (Fin n)} {t : Table n} {w : ℝ} {a : I}

theorem sole_equality (ho : Odd n) (hn : 5≤n) (hs : n=S.card+2*k)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (hg : w<floorPay p t S k a) (he : 2*(liveIn p S).card=S.card+11) :
    ∃ (q : Die n → I) (u : Table n) (U : Finset (Fin n)) (r : ℕ) (b : I),
      U.card+2*r=S.card ∧ (liveIn q U).card+r=(liveIn p S).card ∧
      floorPay p t S k a ≤ floorPay q u U (k+r) b ∧ U.card=7 ∧ (liveIn q U).card=9 ∧
      Joined q U ∧ Expands q U ∧ IrreduciblePay q u U (k+r) b ∧
      NeighboursHigh q U ∧ Straight q U := by
  obtain ⟨q,u,U,r,b,hc,hl,hg',hm,hH,hst⟩ := streamline ho hn hs hw hg
  have hku : n=U.card+2*(k+r) := by omega
  have hx := expansion hm (hall ho hn hku hw (hg.trans_le hg'))
  have hd : DenseOn q U := fun _ => min_degree hx
  have hb := density hd hH
  obtain ⟨h9,h11⟩ := eleven_excess ho hn hku hw (hg.trans_le hg')
  exact ⟨q,u,U,r,b,hc,by omega,hg',by omega,by omega,connected ho hku hm,hx,hm,hH,hst⟩

def Narrow (n : ℕ) (w : ℝ) :=
  ∃ (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (k : ℕ) (a : I),
    n=S.card+2*k ∧ 5≤S.card ∧ 9≤(liveIn p S).card ∧
    S.card+11≤2*(liveIn p S).card ∧ 9*S.card≤8*(liveIn p S).card ∧
    Joined p S ∧ Expands p S ∧ IrreduciblePay p t S k a ∧ terminal p t S ∧
    NeighboursHigh p S ∧ Straight p S ∧ w<floorPay p t S k a

theorem narrow_iff (ho : Odd n) (hn : 5≤n)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w) :
    Narrow n w ↔ ∃ f : Profile n, (∀ i, Measurable (f i)) ∧
      w < min (probAllHeads f) (probAllTails f) := by
  constructor
  · rintro ⟨p,t,S,k,a,hk,_,_,_,_,_,_,_,_,_,_,hg⟩
    obtain ⟨f,hf,h1,h2⟩ := SignedPair.realize p t a k hk
    exact ⟨f,hf,by rw [h1,h2]; exact hg⟩
  intro h
  obtain ⟨p,t,S,a,k,_,hk,_,_,_,_,_,_,_,_,_,_,hg⟩ := (obstruction_iff ho hn hw).mpr h
  obtain ⟨q,u,U,r,b,hc,_,h1,hm,hH,hst⟩ := streamline ho hn hk hw hg
  have hku : n=U.card+2*(k+r) := by omega
  have hu := hg.trans_le h1
  have hx := expansion hm (hall ho hn hku hw hu)
  have hd : DenseOn q U := fun _ => min_degree hx
  obtain ⟨h9,h11⟩ := eleven_excess ho hn hku hw hu
  exact ⟨q,u,U,k+r,b,hku,TriMatch.witness_card_ge_five ho hn q u hku b hw hu,h9,h11,
    density hd hH,connected ho hku hm,hx,hm,no_pair hm,hH,hst,hu⟩

theorem narrow_fixed (ho : Odd n) (hn : 5≤n)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w) :
    IsGreatest (groupPairsValues ((n-3)/2)) (value n) ↔ ¬ Narrow n w := by
  rw [fixed_odd ho hn hw,obstruction_iff ho hn hw,narrow_iff ho hn hw]

theorem narrow_all :
    (∀ n : ℕ, Odd n → 5≤n → IsGreatest (groupPairsValues ((n-3)/2)) (value n)) ↔
    ∀ n : ℕ, Odd n → 5≤n → ∀ w, IsGreatest (groupPairsValues ((n-3)/2)) w →
      ¬Narrow n w := by
  rw [all_odd]
  exact forall_congr' fun n => forall_congr' fun ho => forall_congr' fun hn =>
    forall_congr' fun w => forall_congr' fun hw => by
      rw [obstruction_iff ho hn hw,narrow_iff ho hn hw]

end
end OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
