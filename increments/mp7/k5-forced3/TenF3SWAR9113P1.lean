import TenF3SWAR9113Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9113

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_1 :
    checkCutNonHoles allOrds_9113 faces_9113 (walkB rootBox [(0, false), (4, false), (5, false), (8, false), (1, true), (6, true), (4, true), (0, true), (1, true), (3, true), (6, true), (9, true), (5, true)]) 13
      (walkP (mulMask 10 H9113 T9113) [(0, false), (4, false), (5, false), (8, false), (1, true), (6, true), (4, true), (0, true), (1, true), (3, true), (6, true), (9, true), (5, true)])
      (walkML (initML H9113) [(0, false), (4, false), (5, false), (8, false), (1, true), (6, true), (4, true), (0, true), (1, true), (3, true), (6, true), (9, true), (5, true)])
      (walkML (initML T9113) [(0, false), (4, false), (5, false), (8, false), (1, true), (6, true), (4, true), (0, true), (1, true), (3, true), (6, true), (9, true), (5, true)]) pcut_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_4 :
    checkCutNonHoles allOrds_9113 faces_9113 (walkB rootBox [(0, false), (4, false), (5, true)]) 3
      (walkP (mulMask 10 H9113 T9113) [(0, false), (4, false), (5, true)])
      (walkML (initML H9113) [(0, false), (4, false), (5, true)])
      (walkML (initML T9113) [(0, false), (4, false), (5, true)]) pcut_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, false), (6, true), (5, true), (5, false)]) 9
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, false), (6, true), (5, true), (5, false)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, false), (6, true), (5, true), (5, false)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, false), (6, true), (5, true), (5, false)]) 6 true ptree_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false), (0, false), (4, false), (8, true), (3, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (5, true), (6, true), (7, false), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, false), (8, true)]) 32
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false), (0, false), (4, false), (8, true), (3, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (5, true), (6, true), (7, false), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, false), (8, true)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false), (0, false), (4, false), (8, true), (3, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (5, true), (6, true), (7, false), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, false), (8, true)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false), (0, false), (4, false), (8, true), (3, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (5, true), (6, true), (7, false), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, false), (8, true)]) 9 true ptree_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_13 :
    checkCutNonHoles allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false), (0, false), (4, false), (8, true), (3, false), (2, false), (7, false), (9, false)]) 17
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false), (0, false), (4, false), (8, true), (3, false), (2, false), (7, false), (9, false)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false), (0, false), (4, false), (8, true), (3, false), (2, false), (7, false), (9, false)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false), (0, false), (4, false), (8, true), (3, false), (2, false), (7, false), (9, false)]) pcut_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_16 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false), (3, false), (4, false), (8, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (6, true), (7, false), (0, false), (1, true), (5, true), (6, true), (3, true), (2, false), (4, false)]) 30
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false), (3, false), (4, false), (8, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (6, true), (7, false), (0, false), (1, true), (5, true), (6, true), (3, true), (2, false), (4, false)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false), (3, false), (4, false), (8, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (6, true), (7, false), (0, false), (1, true), (5, true), (6, true), (3, true), (2, false), (4, false)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false), (3, false), (4, false), (8, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (6, true), (7, false), (0, false), (1, true), (5, true), (6, true), (3, true), (2, false), (4, false)]) 7 false ptree_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_19 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false), (3, false), (4, false), (8, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (6, true), (7, false), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, false), (8, false)]) 32
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false), (3, false), (4, false), (8, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (6, true), (7, false), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, false), (8, false)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false), (3, false), (4, false), (8, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (6, true), (7, false), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, false), (8, false)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false), (3, false), (4, false), (8, false), (2, false), (7, false), (9, false), (1, true), (2, false), (4, false), (6, true), (7, false), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, false), (8, false)]) 9 false ptree_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_22 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true)]) 9
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true)]) 5 false ptree_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_25 :
    checkCutNonHoles allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true)]) 6
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true)]) pcut_25 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_28 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (9, true), (5, true), (8, true), (1, true), (3, true), (7, true), (9, true)]) 20
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (9, true), (5, true), (8, true), (1, true), (3, true), (7, true), (9, true)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (9, true), (5, true), (8, true), (1, true), (3, true), (7, true), (9, true)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (9, true), (5, true), (8, true), (1, true), (3, true), (7, true), (9, true)]) 4 true ptree_28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_31 :
    checkCutNonHoles allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true)]) 8
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true)]) pcut_31 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_34 :
    checkCutNonHoles allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, true), (6, true), (6, false)]) 6
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, false)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, false)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, false)]) pcut_34 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_37 :
    checkCutNonHoles allOrds_9113 faces_9113 rootBox 0 (mulMask 10 H9113 T9113) (initML H9113) (initML T9113) pcut_37 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9113
