import SevenLimit
open OMA.S_matching_pennies_pairwise_shared_dice
open BinaryReduction BinaryReduction.Rigidity HallSparse Information
#print axioms SevenEdge5.five_liveIn_ge_eight
#print axioms EightEdge7.c7_all_odd_le
#print axioms EightEdge7.seven_liveIn_ge_eight
#print axioms EightEdgeKron.checkTree8_sound
#print axioms EightEdgeCerts.cert_g1_0_ok
#print axioms EightEdgeCerts.cert_g1_1_ok
#print axioms EightEdgeCerts.cert_g1_2_ok
#print axioms EightEdgeCerts.cert_g2_0_ok
#print axioms EightEdgeCerts.cert_g2_1_ok
#print axioms EightEdgeCerts.cert_g2_2_ok
#print axioms EightEdgeCerts.cert_g3_0_ok
#print axioms EightEdgeCerts.cert_g3_1_ok
#print axioms EightEdgeCerts.cert_g3_2_ok
#print axioms EightEdgeCerts.cert_g4_0_ok
#print axioms EightEdgeCerts.cert_g4_1_ok
#print axioms EightEdgeCerts.cert_g5_0_ok
#print axioms EightEdgeCerts.cert_g5_1_ok
#print axioms EightEdgeWitData.checkAllG1_ok
#print axioms EightEdgeWitData.checkAllG2_ok
#print axioms EightEdgeWitData.checkAllG3_ok
#print axioms EightEdgeWitData.checkAllG4_ok
#print axioms EightEdgeWitData.checkAllG5_ok
#print axioms EightEdge7.seven_eq_eight_classify
#print axioms EightEdge7.lift_bin7_floorPay_le
#print axioms EightEdge7.col_mkQ8_mkT8
#print axioms EightEdge7.bin7_to_eval8
#print axioms EightEdge7.peel_eval8_edge
#print axioms EightEdge7.decoding8_edge_le
#print axioms EightEdge7.indepH8_edge_le
#print axioms EightEdge7.indepT8_edge_le
#print axioms EightEdge7.testBit_bits8_coord
#print axioms EightEdge7.evalMask8_pullback
#print axioms EightEdge7.mask4Of_mem_f4List
#print axioms EightEdge7.checkOne8_dispatch
#print axioms EightEdge7.checkSlice5_extract
#print axioms EightEdge7.pb_dom_of_valid
#print axioms EightEdge7.include3
#print axioms EightEdge7.include4
#print axioms EightEdge7.eval8_complement_sym
#print axioms EightEdge7.ess2_or_peel
#print axioms EightEdge7.ess3_or_peel
#print axioms EightEdge7.ess4_or_peel
#print axioms EightEdge7.graph7_to_eval8
#print axioms EightEdge7.finish_eval8_slice
#print axioms EightEdge7.g1OrbsRaw_sound
#print axioms EightEdge7.g1PbTree_valid
#print axioms EightEdge7.g1_floorPay_le
#print axioms EightEdge7.g2OrbsRaw_sound
#print axioms EightEdge7.g2PbTree_valid
#print axioms EightEdge7.g2_floorPay_le
#print axioms EightEdge7.g3OrbsRaw_sound
#print axioms EightEdge7.g3PbTree_valid
#print axioms EightEdge7.g3_floorPay_le
#print axioms EightEdge7.g4OrbsRaw_sound
#print axioms EightEdge7.g4PbTree_valid
#print axioms EightEdge7.g4_floorPay_le
#print axioms EightEdge7.g5OrbsRaw_sound
#print axioms EightEdge7.g5PbTree_valid
#print axioms EightEdge7.g5_floorPay_le
#print axioms EightEdge7.seven_liveIn_ge_nine
#print axioms EightEdge7.seven_counter_edges_ge_nine
#print axioms OddKernel.equality_nine_vertices
#print axioms OddKernel.sparse_seven
#check EightEdge7.seven_liveIn_ge_nine
#check EightEdge7.seven_counter_edges_ge_nine
#check OddKernel.equality_nine_vertices
#check OddKernel.sparse_seven
example {n k : ℕ} (ho : Odd n) (hn : 7≤n) (p : Die n → I) (t : Table n)
    {S : Finset (Fin n)} (hs : n=S.card+2*k) (hS : S.card=7) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (hg : w<floorPay p t S k a) : 9≤(liveIn p S).card :=
  (EightEdge7.seven_liveIn_ge_nine ho hn p t hs hS a hw hg).2
example {p : Die 7 → I} {t : Table 7} {w : ℝ} (hc : (live p).card≤8)
    (hw : IsGreatest (groupPairsValues ((7-3)/2)) w) :
    min (headPoly p t) (tailPoly p t)≤w :=
  OddKernel.sparse_seven hc hw
