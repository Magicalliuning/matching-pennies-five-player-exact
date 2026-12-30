import TeamExcess
open OMA.S_matching_pennies_pairwise_shared_dice
open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse
#print axioms OddKernel.embed_to_n
#print axioms OddKernel.labelling_exists
#print axioms OddKernel.Labelling.edges
#print axioms OddKernel.Labelling.backup
#print axioms OddKernel.Labelling.reduce
#print axioms OddKernel.Labelling.two
#print axioms OddKernel.Labelling.chain
#print axioms OddKernel.shorten
#print axioms OddKernel.at_nine_neighbours
#print axioms OddKernel.triangle_closed
#print axioms OddKernel.degree_two_nine_impossible
#print axioms OddKernel.eleven_excess
#print axioms OddKernel.full_eleven
#print axioms OddKernel.new_equality
#print axioms OddKernel.nine_shapes
#check OddKernel.shorten
#check OddKernel.at_nine_neighbours
#check OddKernel.eleven_excess
#check OddKernel.full_eleven
#check OddKernel.new_equality

example {n k : ℕ} (ho : Odd n) (hn : 5≤n) (p : Die n → I) (t : Table n)
    (S : Finset (Fin n)) (hk : n=S.card+2*k) (a : I) (w : ℝ)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (h : w < min ((a:ℝ)^k * col p t S true) ((1-(a:ℝ))^k * col p t S false)) :
    S.card+11≤2*(liveIn p S).card :=
  (OddKernel.eleven_excess (a:=a) ho hn hk hw h).2
