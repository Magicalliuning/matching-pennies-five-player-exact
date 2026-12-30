import TenSWAR9668Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9668

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1 :
    checkChild allOrds_9668 faces_9668 (walkB rootBox [(0, false), (2, false), (5, false), (8, false), (3, true), (6, true), (4, false), (1, true), (7, true), (9, true), (4, true), (0, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, false), (3, true), (6, true), (7, true), (9, true), (4, true), (2, false), (5, false), (0, true), (1, true), (3, true), (6, true), (7, true), (9, true)]) 34
      (walkP (mulMask 10 H9668 T9668) [(0, false), (2, false), (5, false), (8, false), (3, true), (6, true), (4, false), (1, true), (7, true), (9, true), (4, true), (0, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, false), (3, true), (6, true), (7, true), (9, true), (4, true), (2, false), (5, false), (0, true), (1, true), (3, true), (6, true), (7, true), (9, true)])
      (walkML (initML H9668) [(0, false), (2, false), (5, false), (8, false), (3, true), (6, true), (4, false), (1, true), (7, true), (9, true), (4, true), (0, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, false), (3, true), (6, true), (7, true), (9, true), (4, true), (2, false), (5, false), (0, true), (1, true), (3, true), (6, true), (7, true), (9, true)])
      (walkML (initML T9668) [(0, false), (2, false), (5, false), (8, false), (3, true), (6, true), (4, false), (1, true), (7, true), (9, true), (4, true), (0, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, false), (3, true), (6, true), (7, true), (9, true), (4, true), (2, false), (5, false), (0, true), (1, true), (3, true), (6, true), (7, true), (9, true)]) 8 false ptree_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_3 :
    checkCutNonHoles allOrds_9668 faces_9668 (walkB rootBox [(0, false), (2, false), (5, false), (8, false), (3, true), (6, true), (4, false), (1, true), (7, true), (9, true), (4, true), (0, true), (1, true), (3, true), (6, true), (7, true), (9, true)]) 17
      (walkP (mulMask 10 H9668 T9668) [(0, false), (2, false), (5, false), (8, false), (3, true), (6, true), (4, false), (1, true), (7, true), (9, true), (4, true), (0, true), (1, true), (3, true), (6, true), (7, true), (9, true)])
      (walkML (initML H9668) [(0, false), (2, false), (5, false), (8, false), (3, true), (6, true), (4, false), (1, true), (7, true), (9, true), (4, true), (0, true), (1, true), (3, true), (6, true), (7, true), (9, true)])
      (walkML (initML T9668) [(0, false), (2, false), (5, false), (8, false), (3, true), (6, true), (4, false), (1, true), (7, true), (9, true), (4, true), (0, true), (1, true), (3, true), (6, true), (7, true), (9, true)]) pcut_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_5 :
    checkChild allOrds_9668 faces_9668 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (0, false), (3, true), (6, true), (7, true)]) 8
      (walkP (mulMask 10 H9668 T9668) [(0, true), (3, true), (6, true), (7, false), (0, false), (3, true), (6, true), (7, true)])
      (walkML (initML H9668) [(0, true), (3, true), (6, true), (7, false), (0, false), (3, true), (6, true), (7, true)])
      (walkML (initML T9668) [(0, true), (3, true), (6, true), (7, false), (0, false), (3, true), (6, true), (7, true)]) 0 false ptree_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7 :
    checkChild allOrds_9668 faces_9668 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false)]) 10
      (walkP (mulMask 10 H9668 T9668) [(0, true), (3, true), (6, true), (7, false), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false)])
      (walkML (initML H9668) [(0, true), (3, true), (6, true), (7, false), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false)])
      (walkML (initML T9668) [(0, true), (3, true), (6, true), (7, false), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false)]) 6 true ptree_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_9 :
    checkCutNonHoles allOrds_9668 faces_9668 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (0, true)]) 5
      (walkP (mulMask 10 H9668 T9668) [(0, true), (3, true), (6, true), (7, false), (0, true)])
      (walkML (initML H9668) [(0, true), (3, true), (6, true), (7, false), (0, true)])
      (walkML (initML T9668) [(0, true), (3, true), (6, true), (7, false), (0, true)]) pcut_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_11 :
    checkCutNonHoles allOrds_9668 faces_9668 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (1, true), (8, false), (4, false), (5, false), (2, false), (9, true), (4, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true)]) 19
      (walkP (mulMask 10 H9668 T9668) [(0, true), (3, true), (6, true), (7, true), (0, false), (1, true), (8, false), (4, false), (5, false), (2, false), (9, true), (4, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true)])
      (walkML (initML H9668) [(0, true), (3, true), (6, true), (7, true), (0, false), (1, true), (8, false), (4, false), (5, false), (2, false), (9, true), (4, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true)])
      (walkML (initML T9668) [(0, true), (3, true), (6, true), (7, true), (0, false), (1, true), (8, false), (4, false), (5, false), (2, false), (9, true), (4, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true)]) pcut_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_13 :
    checkCutNonHoles allOrds_9668 faces_9668 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (1, true)]) 6
      (walkP (mulMask 10 H9668 T9668) [(0, true), (3, true), (6, true), (7, true), (0, false), (1, true)])
      (walkML (initML H9668) [(0, true), (3, true), (6, true), (7, true), (0, false), (1, true)])
      (walkML (initML T9668) [(0, true), (3, true), (6, true), (7, true), (0, false), (1, true)]) pcut_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_15 :
    checkCutNonHoles allOrds_9668 faces_9668 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, false), (0, false), (3, false)]) 10
      (walkP (mulMask 10 H9668 T9668) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, false), (0, false), (3, false)])
      (walkML (initML H9668) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, false), (0, false), (3, false)])
      (walkML (initML T9668) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, false), (0, false), (3, false)]) pcut_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_17 :
    checkChild allOrds_9668 faces_9668 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true)]) 8
      (walkP (mulMask 10 H9668 T9668) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true)])
      (walkML (initML H9668) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true)])
      (walkML (initML T9668) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true)]) 0 true ptree_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_19 :
    checkCutNonHoles allOrds_9668 faces_9668 (walkB rootBox [(0, false)]) 1
      (walkP (mulMask 10 H9668 T9668) [(0, false)])
      (walkML (initML H9668) [(0, false)])
      (walkML (initML T9668) [(0, false)]) pcut_19 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9668
