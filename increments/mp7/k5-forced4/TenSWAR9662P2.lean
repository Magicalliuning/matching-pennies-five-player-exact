import TenSWAR9662Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9662

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_2 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, false)]) 1
      (walkP (mulMask 10 H9662 T9662) [(1, false)])
      (walkML (initML H9662) [(1, false)])
      (walkML (initML T9662) [(1, false)]) 3 false ptree_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_5 :
    checkCutNonHoles allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, false), (3, true)]) 3
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, false), (3, true)])
      (walkML (initML H9662) [(1, true), (2, false), (3, true)])
      (walkML (initML T9662) [(1, true), (2, false), (3, true)]) pcut_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, false), (4, false), (7, true)]) 8
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, false), (4, false), (7, true)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, false), (4, false), (7, true)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, false), (4, false), (7, true)]) 6 true ptree_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_11 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false), (2, false), (6, true), (5, false), (7, true), (9, false), (1, true), (3, true), (4, false), (7, true), (8, true), (8, true), (8, true)]) 20
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false), (2, false), (6, true), (5, false), (7, true), (9, false), (1, true), (3, true), (4, false), (7, true), (8, true), (8, true), (8, true)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false), (2, false), (6, true), (5, false), (7, true), (9, false), (1, true), (3, true), (4, false), (7, true), (8, true), (8, true), (8, true)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false), (2, false), (6, true), (5, false), (7, true), (9, false), (1, true), (3, true), (4, false), (7, true), (8, true), (8, true), (8, true)]) 2 false ptree_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_14 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false)]) 8
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false)]) 2 true ptree_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_17 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, true), (0, false), (3, true), (5, true), (1, true), (4, false), (6, false), (7, true), (8, true), (9, true), (0, false), (0, false), (0, false), (1, true), (1, true), (2, false), (5, false), (9, false), (3, true), (3, true), (4, false), (1, true), (3, true), (4, false), (4, false), (6, false), (7, true), (7, true), (7, true), (8, true), (8, true), (8, true), (0, false)]) 53
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, true), (0, false), (3, true), (5, true), (1, true), (4, false), (6, false), (7, true), (8, true), (9, true), (0, false), (0, false), (0, false), (1, true), (1, true), (2, false), (5, false), (9, false), (3, true), (3, true), (4, false), (1, true), (3, true), (4, false), (4, false), (6, false), (7, true), (7, true), (7, true), (8, true), (8, true), (8, true), (0, false)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, true), (0, false), (3, true), (5, true), (1, true), (4, false), (6, false), (7, true), (8, true), (9, true), (0, false), (0, false), (0, false), (1, true), (1, true), (2, false), (5, false), (9, false), (3, true), (3, true), (4, false), (1, true), (3, true), (4, false), (4, false), (6, false), (7, true), (7, true), (7, true), (8, true), (8, true), (8, true), (0, false)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, true), (0, false), (3, true), (5, true), (1, true), (4, false), (6, false), (7, true), (8, true), (9, true), (0, false), (0, false), (0, false), (1, true), (1, true), (2, false), (5, false), (9, false), (3, true), (3, true), (4, false), (1, true), (3, true), (4, false), (4, false), (6, false), (7, true), (7, true), (7, true), (8, true), (8, true), (8, true), (0, false)]) 4 false ptree_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_20 :
    checkCutNonHoles allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, false)]) 21
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, false)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, false)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, false)]) pcut_20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_23 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, true)]) 9
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, true)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, true)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, true)]) 6 false ptree_23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_26 :
    checkCutNonHoles allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, false)]) 6
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, false)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, false)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, false)]) pcut_26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_29 :
    checkCutNonHoles allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true)]) 2
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true)])
      (walkML (initML H9662) [(1, true), (2, true)])
      (walkML (initML T9662) [(1, true), (2, true)]) pcut_29 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9662
