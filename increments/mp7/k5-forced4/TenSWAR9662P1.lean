import TenSWAR9662Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9662

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, false), (3, true)]) 2
      (walkP (mulMask 10 H9662 T9662) [(1, false), (3, true)])
      (walkML (initML H9662) [(1, false), (3, true)])
      (walkML (initML T9662) [(1, false), (3, true)]) 5 false ptree_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_4 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, false), (3, true)]) 3
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, false), (3, true)])
      (walkML (initML H9662) [(1, true), (2, false), (3, true)])
      (walkML (initML T9662) [(1, true), (2, false), (3, true)]) 6 false ptree_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, false), (6, true)]) 5
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, false), (6, true)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, false), (6, true)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, false), (6, true)]) 0 false ptree_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false), (2, false), (6, true), (5, false), (7, true), (9, false), (1, true), (3, true), (4, false), (7, true), (8, true), (8, true), (8, true), (2, true), (0, false), (3, true), (5, true), (1, true), (4, false)]) 26
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false), (2, false), (6, true), (5, false), (7, true), (9, false), (1, true), (3, true), (4, false), (7, true), (8, true), (8, true), (8, true), (2, true), (0, false), (3, true), (5, true), (1, true), (4, false)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false), (2, false), (6, true), (5, false), (7, true), (9, false), (1, true), (3, true), (4, false), (7, true), (8, true), (8, true), (8, true), (2, true), (0, false), (3, true), (5, true), (1, true), (4, false)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false), (2, false), (6, true), (5, false), (7, true), (9, false), (1, true), (3, true), (4, false), (7, true), (8, true), (8, true), (8, true), (2, true), (0, false), (3, true), (5, true), (1, true), (4, false)]) 6 true ptree_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_13 :
    checkCutNonHoles allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false), (2, false), (6, true), (5, false)]) 11
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false), (2, false), (6, true), (5, false)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false), (2, false), (6, true), (5, false)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false), (2, false), (6, true), (5, false)]) pcut_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_16 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, true), (0, false), (3, true), (5, false), (1, true), (4, false), (6, false), (7, true), (8, true), (9, true), (5, true), (2, false), (9, false), (0, false), (0, false), (0, false), (1, true)]) 37
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, true), (0, false), (3, true), (5, false), (1, true), (4, false), (6, false), (7, true), (8, true), (9, true), (5, true), (2, false), (9, false), (0, false), (0, false), (0, false), (1, true)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, true), (0, false), (3, true), (5, false), (1, true), (4, false), (6, false), (7, true), (8, true), (9, true), (5, true), (2, false), (9, false), (0, false), (0, false), (0, false), (1, true)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, true), (0, false), (3, true), (5, false), (1, true), (4, false), (6, false), (7, true), (8, true), (9, true), (5, true), (2, false), (9, false), (0, false), (0, false), (0, false), (1, true)]) 1 true ptree_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_19 :
    checkCutNonHoles allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, true), (0, false), (3, true), (5, true)]) 24
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, true), (0, false), (3, true), (5, true)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, true), (0, false), (3, true), (5, true)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, true), (0, false), (3, true), (5, true)]) pcut_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_22 :
    checkCutNonHoles allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true)]) 10
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true)]) pcut_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_25 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true)]) 6
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true)]) 7 false ptree_25 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_28 :
    checkCutNonHoles allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true)]) 4
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true)]) pcut_28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_31 :
    checkCutNonHoles allOrds_9662 faces_9662 rootBox 0 (mulMask 10 H9662 T9662) (initML H9662) (initML T9662) pcut_31 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9662
