import TenF3SWAR9113Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9113

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, false), (4, false), (5, false), (8, false), (1, true), (6, true), (4, true), (0, true), (1, true), (3, true), (6, true), (9, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, true), (9, true)]) 20
      (walkP (mulMask 10 H9113 T9113) [(0, false), (4, false), (5, false), (8, false), (1, true), (6, true), (4, true), (0, true), (1, true), (3, true), (6, true), (9, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, true), (9, true)])
      (walkML (initML H9113) [(0, false), (4, false), (5, false), (8, false), (1, true), (6, true), (4, true), (0, true), (1, true), (3, true), (6, true), (9, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, true), (9, true)])
      (walkML (initML T9113) [(0, false), (4, false), (5, false), (8, false), (1, true), (6, true), (4, true), (0, true), (1, true), (3, true), (6, true), (9, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, true), (9, true)]) 4 false ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_3 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, false), (4, false), (5, true)]) 3
      (walkP (mulMask 10 H9113 T9113) [(0, false), (4, false), (5, true)])
      (walkML (initML H9113) [(0, false), (4, false), (5, true)])
      (walkML (initML T9113) [(0, false), (4, false), (5, true)]) 8 false ptree_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_6 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, false), (6, true), (5, false)]) 8
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, false), (6, true), (5, false)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, false), (6, true), (5, false)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, false), (6, true), (5, false)]) 2 true ptree_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_9 :
    checkCutNonHoles allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, false), (6, true)]) 7
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, false), (6, true)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, false), (6, true)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, false), (6, true)]) pcut_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_12 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false), (0, false), (4, false), (8, true), (3, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (5, true), (6, true), (7, false)]) 23
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false), (0, false), (4, false), (8, true), (3, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (5, true), (6, true), (7, false)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false), (0, false), (4, false), (8, true), (3, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (5, true), (6, true), (7, false)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false), (0, false), (4, false), (8, true), (3, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (5, true), (6, true), (7, false)]) 0 false ptree_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_15 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false)]) 8
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false)]) 3 false ptree_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_18 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false), (3, false), (4, false), (8, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (6, true), (7, false), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, false), (8, false), (9, true), (0, false), (3, false), (9, false), (1, true), (1, true), (1, true), (2, false), (2, false), (4, false), (4, false), (5, true), (5, true)]) 45
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false), (3, false), (4, false), (8, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (6, true), (7, false), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, false), (8, false), (9, true), (0, false), (3, false), (9, false), (1, true), (1, true), (1, true), (2, false), (2, false), (4, false), (4, false), (5, true), (5, true)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false), (3, false), (4, false), (8, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (6, true), (7, false), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, false), (8, false), (9, true), (0, false), (3, false), (9, false), (1, true), (1, true), (1, true), (2, false), (2, false), (4, false), (4, false), (5, true), (5, true)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false), (3, false), (4, false), (8, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (6, true), (7, false), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, false), (8, false), (9, true), (0, false), (3, false), (9, false), (1, true), (1, true), (1, true), (2, false), (2, false), (4, false), (4, false), (5, true), (5, true)]) 5 true ptree_18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_21 :
    checkCutNonHoles allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false)]) 12
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false)]) pcut_21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_24 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, true)]) 7
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, true)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, true)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, true)]) 4 true ptree_24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_27 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (9, true), (5, true), (8, true), (1, true), (3, true), (7, true), (9, true), (4, false)]) 21
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (9, true), (5, true), (8, true), (1, true), (3, true), (7, true), (9, true), (4, false)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (9, true), (5, true), (8, true), (1, true), (3, true), (7, true), (9, true), (4, false)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (9, true), (5, true), (8, true), (1, true), (3, true), (7, true), (9, true), (4, false)]) 5 false ptree_27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_30 :
    checkCutNonHoles allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false)]) 11
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false)]) pcut_30 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_33 :
    checkCutNonHoles allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, true)]) 7
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, true)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, true)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, true)]) pcut_33 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_36 :
    checkCutNonHoles allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false)]) 4
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false)]) pcut_36 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9113
