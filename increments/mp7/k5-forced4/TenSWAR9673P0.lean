import TenSWAR9673Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9673

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, false), (8, false), (4, false), (5, false), (3, true), (6, true), (7, true), (4, true), (0, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false)]) 22
      (walkP (mulMask 10 H9673 T9673) [(0, false), (8, false), (4, false), (5, false), (3, true), (6, true), (7, true), (4, true), (0, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false)])
      (walkML (initML H9673) [(0, false), (8, false), (4, false), (5, false), (3, true), (6, true), (7, true), (4, true), (0, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false)])
      (walkML (initML T9673) [(0, false), (8, false), (4, false), (5, false), (3, true), (6, true), (7, true), (4, true), (0, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false)]) 5 false ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_7 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, false), (8, false), (4, true)]) 3
      (walkP (mulMask 10 H9673 T9673) [(0, false), (8, false), (4, true)])
      (walkML (initML H9673) [(0, false), (8, false), (4, true)])
      (walkML (initML T9673) [(0, false), (8, false), (4, true)]) pcut_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_14 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true), (7, true), (5, false), (9, true), (4, true), (0, false)]) 13
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true), (7, true), (5, false), (9, true), (4, true), (0, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true), (7, true), (5, false), (9, true), (4, true), (0, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true), (7, true), (5, false), (9, true), (4, true), (0, false)]) pcut_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_21 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true)]) 9
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true)]) 4 true ptree_21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_28 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false), (0, false), (1, false), (6, false), (3, true), (4, true), (9, false), (2, true), (5, true), (7, true), (8, false), (8, false), (9, false), (9, false), (0, true), (4, true), (1, true), (2, true), (3, true), (5, true), (7, true), (8, false), (9, false)]) 31
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false), (0, false), (1, false), (6, false), (3, true), (4, true), (9, false), (2, true), (5, true), (7, true), (8, false), (8, false), (9, false), (9, false), (0, true), (4, true), (1, true), (2, true), (3, true), (5, true), (7, true), (8, false), (9, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false), (0, false), (1, false), (6, false), (3, true), (4, true), (9, false), (2, true), (5, true), (7, true), (8, false), (8, false), (9, false), (9, false), (0, true), (4, true), (1, true), (2, true), (3, true), (5, true), (7, true), (8, false), (9, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false), (0, false), (1, false), (6, false), (3, true), (4, true), (9, false), (2, true), (5, true), (7, true), (8, false), (8, false), (9, false), (9, false), (0, true), (4, true), (1, true), (2, true), (3, true), (5, true), (7, true), (8, false), (9, false)]) 6 false ptree_28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_35 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, true), (4, true), (1, false), (2, true), (3, true), (5, false), (7, true), (8, false), (9, false), (6, true), (1, true), (0, false), (6, false), (2, true)]) 36
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, true), (4, true), (1, false), (2, true), (3, true), (5, false), (7, true), (8, false), (9, false), (6, true), (1, true), (0, false), (6, false), (2, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, true), (4, true), (1, false), (2, true), (3, true), (5, false), (7, true), (8, false), (9, false), (6, true), (1, true), (0, false), (6, false), (2, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, true), (4, true), (1, false), (2, true), (3, true), (5, false), (7, true), (8, false), (9, false), (6, true), (1, true), (0, false), (6, false), (2, true)]) 2 true ptree_35 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_42 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, true), (3, true)]) 16
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, true), (3, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, true), (3, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, true), (3, true)]) 1 false ptree_42 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_49 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true)]) 6
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true)]) pcut_49 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_56 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false), (8, false), (0, true), (3, true), (0, true), (3, true), (6, true), (7, true), (1, false), (1, false), (1, false), (2, true), (2, true), (2, true), (4, true), (4, true)]) 24
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false), (8, false), (0, true), (3, true), (0, true), (3, true), (6, true), (7, true), (1, false), (1, false), (1, false), (2, true), (2, true), (2, true), (4, true), (4, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false), (8, false), (0, true), (3, true), (0, true), (3, true), (6, true), (7, true), (1, false), (1, false), (1, false), (2, true), (2, true), (2, true), (4, true), (4, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false), (8, false), (0, true), (3, true), (0, true), (3, true), (6, true), (7, true), (1, false), (1, false), (1, false), (2, true), (2, true), (2, true), (4, true), (4, true)]) 4 true ptree_56 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_63 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, true)]) 9
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, true)]) pcut_63 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_70 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true), (3, true), (1, false), (2, true), (5, false), (4, true), (9, false), (1, false), (1, false), (1, false), (2, true), (2, true), (4, true), (4, true), (5, false), (5, false), (5, false)]) 31
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true), (3, true), (1, false), (2, true), (5, false), (4, true), (9, false), (1, false), (1, false), (1, false), (2, true), (2, true), (4, true), (4, true), (5, false), (5, false), (5, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true), (3, true), (1, false), (2, true), (5, false), (4, true), (9, false), (1, false), (1, false), (1, false), (2, true), (2, true), (4, true), (4, true), (5, false), (5, false), (5, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true), (3, true), (1, false), (2, true), (5, false), (4, true), (9, false), (1, false), (1, false), (1, false), (2, true), (2, true), (4, true), (4, true), (5, false), (5, false), (5, false)]) 9 false ptree_70 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_77 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false)]) 12
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false)]) pcut_77 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_84 :
    checkCutNonHoles allOrds_9673 faces_9673 rootBox 0 (mulMask 10 H9673 T9673) (initML H9673) (initML T9673) pcut_84 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9673
