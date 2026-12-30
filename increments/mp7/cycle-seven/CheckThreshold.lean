import OddCount

open OMA.S_matching_pennies_pairwise_shared_dice
open BinaryReduction BinaryReduction.Rigidity Information HallSparse
#print axioms SevenEdge5.five_liveIn_ge_eight
#print axioms EightEdgeK3.mul_le_4832_lt
#print axioms SixEdge.c7_aaaaa_bound
#print axioms EightEdge7.avg_eq_sum_over_edges
#print axioms EightEdge7.embed7_to_n
#print axioms EightEdge7.c7_all_odd_le
#print axioms EightEdge7.seven_liveIn_ge_eight
#print axioms OddKernel.prune_card
#print axioms OddKernel.prune
#print axioms OddKernel.five_or_large
#print axioms OddKernel.dense_edges
#print axioms OddKernel.nine_excess
#print axioms OddKernel.equality_set
#print axioms OddKernel.global_edges
#check EightEdge7.c7_all_odd_le
#check EightEdge7.seven_liveIn_ge_eight
#check OddKernel.nine_excess
#check OddKernel.equality_set
#check OddKernel.global_edges
example {n : ℕ} (ho : Odd n) (hn : 5≤n) {p : Die n → I} {t : Table n} {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (hg : w<min (headPoly p t) (tailPoly p t)) :
    (n-3)/2+6 ≤ (live p).card := OddKernel.global_edges ho hn hw hg
example {n k : ℕ} (ho : Odd n) (hn : 7≤n) {p : Die n → I} {t : Table n} {w : ℝ}
    {S : Finset (Fin n)} (hs : n=7+2*k) (hS : S.card=7) (r : I)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (hg : w<floorPay p t S k r) :
    8≤(liveIn p S).card := (EightEdge7.seven_liveIn_ge_eight ho hn p t (by omega) hS r hw hg).2
