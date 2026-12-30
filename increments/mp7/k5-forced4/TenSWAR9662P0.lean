import TenSWAR9662Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9662

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, false), (3, true), (5, true), (1, true), (2, true), (6, true)]) 6
      (walkP (mulMask 10 H9662 T9662) [(1, false), (3, true), (5, true), (1, true), (2, true), (6, true)])
      (walkML (initML H9662) [(1, false), (3, true), (5, true), (1, true), (2, true), (6, true)])
      (walkML (initML T9662) [(1, false), (3, true), (5, true), (1, true), (2, true), (6, true)]) 0 false ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_3 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, false), (3, true), (6, true), (2, true), (5, true)]) 6
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, false), (3, true), (6, true), (2, true), (5, true)])
      (walkML (initML H9662) [(1, true), (2, false), (3, true), (6, true), (2, true), (5, true)])
      (walkML (initML T9662) [(1, true), (2, false), (3, true), (6, true), (2, true), (5, true)]) 4 false ptree_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_6 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, false), (3, true), (5, true)]) 5
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, false), (3, true), (5, true)])
      (walkML (initML H9662) [(1, true), (2, true), (3, false), (3, true), (5, true)])
      (walkML (initML T9662) [(1, true), (2, true), (3, false), (3, true), (5, true)]) 6 true ptree_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, false), (4, false)]) 7
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, false), (4, false)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, false), (4, false)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, false), (4, false)]) 7 false ptree_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_12 :
    checkCutNonHoles allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false), (2, false), (6, true), (5, false), (7, true), (9, false), (1, true), (3, true), (4, false)]) 16
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false), (2, false), (6, true), (5, false), (7, true), (9, false), (1, true), (3, true), (4, false)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false), (2, false), (6, true), (5, false), (7, true), (9, false), (1, true), (3, true), (4, false)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false), (2, false), (6, true), (5, false), (7, true), (9, false), (1, true), (3, true), (4, false)]) pcut_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_15 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, false), (0, false), (1, true), (3, true), (5, true), (4, false), (6, false), (7, true), (8, true), (9, true), (2, true), (5, false), (9, false), (0, false), (0, false), (0, false)]) 36
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, false), (0, false), (1, true), (3, true), (5, true), (4, false), (6, false), (7, true), (8, true), (9, true), (2, true), (5, false), (9, false), (0, false), (0, false), (0, false)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, false), (0, false), (1, true), (3, true), (5, true), (4, false), (6, false), (7, true), (8, true), (9, true), (2, true), (5, false), (9, false), (0, false), (0, false), (0, false)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, false), (0, false), (1, true), (3, true), (5, true), (4, false), (6, false), (7, true), (8, true), (9, true), (2, true), (5, false), (9, false), (0, false), (0, false), (0, false)]) 1 true ptree_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_18 :
    checkCutNonHoles allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, true), (0, false), (3, true), (5, true), (1, true), (4, false), (6, false), (7, true), (8, true), (9, true)]) 30
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, true), (0, false), (3, true), (5, true), (1, true), (4, false), (6, false), (7, true), (8, true), (9, true)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, true), (0, false), (3, true), (5, true), (1, true), (4, false), (6, false), (7, true), (8, true), (9, true)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, true), (0, false), (3, true), (5, true), (1, true), (4, false), (6, false), (7, true), (8, true), (9, true)]) pcut_18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_21 :
    checkCutNonHoles allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false)]) 14
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false)]) pcut_21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_24 :
    checkCutNonHoles allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true)]) 8
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true)]) pcut_24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_27 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true)]) 4
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true)]) 0 true ptree_27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_30 :
    checkCutNonHoles allOrds_9662 faces_9662 (walkB rootBox [(1, false)]) 1
      (walkP (mulMask 10 H9662 T9662) [(1, false)])
      (walkML (initML H9662) [(1, false)])
      (walkML (initML T9662) [(1, false)]) pcut_30 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9662
