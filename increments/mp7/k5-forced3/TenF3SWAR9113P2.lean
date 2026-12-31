import TenF3SWAR9113Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9113

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_2 :
    checkCutNonHoles allOrds_9113 faces_9113 (walkB rootBox [(0, false), (4, false), (5, false), (8, false)]) 4
      (walkP (mulMask 10 H9113 T9113) [(0, false), (4, false), (5, false), (8, false)])
      (walkML (initML H9113) [(0, false), (4, false), (5, false), (8, false)])
      (walkML (initML T9113) [(0, false), (4, false), (5, false), (8, false)]) pcut_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_5 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, false), (5, true), (7, false)]) 7
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, false), (5, true), (7, false)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, false), (5, true), (7, false)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, false), (5, true), (7, false)]) 3 true ptree_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, false), (6, true), (5, true)]) 8
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, false), (6, true), (5, true)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, false), (6, true), (5, true)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, false), (6, true), (5, true)]) 5 true ptree_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_11 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false), (0, false), (4, false), (8, true), (3, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (5, true), (6, true), (7, false), (0, true), (5, true)]) 25
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false), (0, false), (4, false), (8, true), (3, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (5, true), (6, true), (7, false), (0, true), (5, true)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false), (0, false), (4, false), (8, true), (3, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (5, true), (6, true), (7, false), (0, true), (5, true)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false), (0, false), (4, false), (8, true), (3, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (5, true), (6, true), (7, false), (0, true), (5, true)]) 3 false ptree_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_14 :
    checkCutNonHoles allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false), (0, false)]) 11
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false), (0, false)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false), (0, false)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false), (0, false)]) pcut_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_17 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false), (3, false), (4, false), (8, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (6, true), (7, false), (0, true), (5, true), (3, false), (1, true), (2, false), (4, false), (6, true)]) 30
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false), (3, false), (4, false), (8, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (6, true), (7, false), (0, true), (5, true), (3, false), (1, true), (2, false), (4, false), (6, true)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false), (3, false), (4, false), (8, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (6, true), (7, false), (0, true), (5, true), (3, false), (1, true), (2, false), (4, false), (6, true)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false), (3, false), (4, false), (8, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (6, true), (7, false), (0, true), (5, true), (3, false), (1, true), (2, false), (4, false), (6, true)]) 7 false ptree_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_20 :
    checkCutNonHoles allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false), (3, false), (4, false), (8, false), (2, false), (7, false), (9, false)]) 18
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false), (3, false), (4, false), (8, false), (2, false), (7, false), (9, false)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false), (3, false), (4, false), (8, false), (2, false), (7, false), (9, false)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false), (3, false), (4, false), (8, false), (2, false), (7, false), (9, false)]) pcut_20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_23 :
    checkCutNonHoles allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true)]) 8
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true)]) pcut_23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_26 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, true), (6, true), (6, false)]) 6
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, false)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, false)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, false)]) 0 false ptree_26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_29 :
    checkCutNonHoles allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (9, true), (5, true)]) 15
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (9, true), (5, true)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (9, true), (5, true)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (9, true), (5, true)]) pcut_29 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_32 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, true), (1, true)]) 8
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, true), (1, true)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, true), (1, true)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, true), (1, true)]) 2 true ptree_32 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_35 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, true)]) 4
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, true)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, true)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, true)]) 6 false ptree_35 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9113
