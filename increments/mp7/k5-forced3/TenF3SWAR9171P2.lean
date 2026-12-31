import TenF3SWAR9171Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9171

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_2 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (5, false), (4, true)]) 8
      (walkP (mulMask 10 H9171 T9171) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (5, false), (4, true)])
      (walkML (initML H9171) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (5, false), (4, true)])
      (walkML (initML T9171) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (5, false), (4, true)]) pcut_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_6 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, false), (0, true)]) 2
      (walkP (mulMask 10 H9171 T9171) [(0, false), (0, true)])
      (walkML (initML H9171) [(0, false), (0, true)])
      (walkML (initML T9171) [(0, false), (0, true)]) pcut_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, false)]) 5
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, false)]) 3 true ptree_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_14 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, false), (7, true), (4, true), (3, false), (3, false), (5, true), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true)]) 21
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, false), (7, true), (4, true), (3, false), (3, false), (5, true), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, false), (7, true), (4, true), (3, false), (3, false), (5, true), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, false), (7, true), (4, true), (3, false), (3, false), (5, true), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true)]) 0 false ptree_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_18 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false)]) 8
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false)]) 6 false ptree_18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_22 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false), (2, false), (8, false), (1, true), (0, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true)]) 36
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false), (2, false), (8, false), (1, true), (0, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false), (2, false), (8, false), (1, true), (0, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false), (2, false), (8, false), (1, true), (0, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true)]) 2 false ptree_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_26 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false)]) 17
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false)]) pcut_26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_30 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true)]) 25
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true)]) 2 true ptree_30 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_34 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, true), (0, false), (1, false), (6, false), (2, false), (3, false), (4, true), (5, false), (7, true), (9, true)]) 37
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, true), (0, false), (1, false), (6, false), (2, false), (3, false), (4, true), (5, false), (7, true), (9, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, true), (0, false), (1, false), (6, false), (2, false), (3, false), (4, true), (5, false), (7, true), (9, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, true), (0, false), (1, false), (6, false), (2, false), (3, false), (4, true), (5, false), (7, true), (9, true)]) 8 false ptree_34 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_38 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false)]) 16
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false)]) pcut_38 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_42 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false)]) 6
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false)]) pcut_42 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_46 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, false), (4, true)]) 8
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, false), (4, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, false), (4, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, false), (4, true)]) pcut_46 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_50 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, false)]) 22
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, false)]) pcut_50 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_54 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, true), (6, false), (0, false)]) 7
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, false), (0, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, false), (0, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, false), (0, false)]) 1 true ptree_54 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_58 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (5, true)]) 14
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (5, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (5, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (5, true)]) pcut_58 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_62 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false), (7, false), (5, false), (3, true), (9, true), (1, false), (4, true), (5, true), (7, true), (0, true), (4, true), (8, true), (9, true)]) 20
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false), (7, false), (5, false), (3, true), (9, true), (1, false), (4, true), (5, true), (7, true), (0, true), (4, true), (8, true), (9, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false), (7, false), (5, false), (3, true), (9, true), (1, false), (4, true), (5, true), (7, true), (0, true), (4, true), (8, true), (9, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false), (7, false), (5, false), (3, true), (9, true), (1, false), (4, true), (5, true), (7, true), (0, true), (4, true), (8, true), (9, true)]) 3 true ptree_62 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_66 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true)]) 7
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true)]) pcut_66 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9171
