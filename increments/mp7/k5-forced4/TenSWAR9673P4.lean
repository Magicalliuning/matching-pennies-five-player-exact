import TenSWAR9673Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9673

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_4 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, false), (8, false), (4, false)]) 3
      (walkP (mulMask 10 H9673 T9673) [(0, false), (8, false), (4, false)])
      (walkML (initML H9673) [(0, false), (8, false), (4, false)])
      (walkML (initML T9673) [(0, false), (8, false), (4, false)]) 5 true ptree_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_11 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true), (7, true), (5, false), (9, true), (4, true), (0, false), (5, false), (8, true), (3, false), (1, false), (9, false), (1, false), (2, true), (4, true), (5, false), (0, true), (3, true), (1, false), (2, true), (4, true), (5, false), (6, true), (7, true), (8, true)]) 31
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true), (7, true), (5, false), (9, true), (4, true), (0, false), (5, false), (8, true), (3, false), (1, false), (9, false), (1, false), (2, true), (4, true), (5, false), (0, true), (3, true), (1, false), (2, true), (4, true), (5, false), (6, true), (7, true), (8, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true), (7, true), (5, false), (9, true), (4, true), (0, false), (5, false), (8, true), (3, false), (1, false), (9, false), (1, false), (2, true), (4, true), (5, false), (0, true), (3, true), (1, false), (2, true), (4, true), (5, false), (6, true), (7, true), (8, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true), (7, true), (5, false), (9, true), (4, true), (0, false), (5, false), (8, true), (3, false), (1, false), (9, false), (1, false), (2, true), (4, true), (5, false), (0, true), (3, true), (1, false), (2, true), (4, true), (5, false), (6, true), (7, true), (8, true)]) 9 true ptree_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_18 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true), (4, false), (9, true), (0, false), (4, false), (8, true), (3, false), (2, false), (6, true), (9, false), (1, true), (2, false), (4, false), (5, true)]) 22
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true), (4, false), (9, true), (0, false), (4, false), (8, true), (3, false), (2, false), (6, true), (9, false), (1, true), (2, false), (4, false), (5, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true), (4, false), (9, true), (0, false), (4, false), (8, true), (3, false), (2, false), (6, true), (9, false), (1, true), (2, false), (4, false), (5, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true), (4, false), (9, true), (0, false), (4, false), (8, true), (3, false), (2, false), (6, true), (9, false), (1, true), (2, false), (4, false), (5, true)]) 0 false ptree_18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_25 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, false), (4, true), (0, false), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true)]) 17
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, false), (4, true), (0, false), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, false), (4, true), (0, false), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, false), (4, true), (0, false), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true)]) pcut_25 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_32 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false), (0, false)]) 10
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false), (0, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false), (0, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false), (0, false)]) 1 true ptree_32 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_39 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, true)]) 23
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, true)]) pcut_39 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_46 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false)]) 12
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false)]) pcut_46 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_53 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, true), (2, false), (7, false), (6, false), (8, false), (1, true), (3, true), (4, false), (0, true), (1, true), (2, false), (2, false), (4, false), (4, false), (5, true), (5, true), (5, true), (9, true), (6, true), (7, true), (0, true), (1, true), (2, false), (3, true), (4, false), (5, true), (9, true)]) 33
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, true), (2, false), (7, false), (6, false), (8, false), (1, true), (3, true), (4, false), (0, true), (1, true), (2, false), (2, false), (4, false), (4, false), (5, true), (5, true), (5, true), (9, true), (6, true), (7, true), (0, true), (1, true), (2, false), (3, true), (4, false), (5, true), (9, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, true), (2, false), (7, false), (6, false), (8, false), (1, true), (3, true), (4, false), (0, true), (1, true), (2, false), (2, false), (4, false), (4, false), (5, true), (5, true), (5, true), (9, true), (6, true), (7, true), (0, true), (1, true), (2, false), (3, true), (4, false), (5, true), (9, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, true), (2, false), (7, false), (6, false), (8, false), (1, true), (3, true), (4, false), (0, true), (1, true), (2, false), (2, false), (4, false), (4, false), (5, true), (5, true), (5, true), (9, true), (6, true), (7, true), (0, true), (1, true), (2, false), (3, true), (4, false), (5, true), (9, true)]) 8 true ptree_53 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_60 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false), (8, true), (6, true), (0, true), (7, true), (0, true), (3, true), (3, true), (1, true), (1, true), (1, true), (2, false), (2, false), (2, false), (4, false), (4, false), (4, false), (5, true)]) 26
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false), (8, true), (6, true), (0, true), (7, true), (0, true), (3, true), (3, true), (1, true), (1, true), (1, true), (2, false), (2, false), (2, false), (4, false), (4, false), (4, false), (5, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false), (8, true), (6, true), (0, true), (7, true), (0, true), (3, true), (3, true), (1, true), (1, true), (1, true), (2, false), (2, false), (2, false), (4, false), (4, false), (4, false), (5, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false), (8, true), (6, true), (0, true), (7, true), (0, true), (3, true), (3, true), (1, true), (1, true), (1, true), (2, false), (2, false), (2, false), (4, false), (4, false), (4, false), (5, true)]) 0 true ptree_60 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_67 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, false), (3, true), (4, false)]) 17
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, false), (3, true), (4, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, false), (3, true), (4, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, false), (3, true), (4, false)]) pcut_67 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_74 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true)]) 15
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true)]) pcut_74 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_81 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true)]) 5
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true)]) pcut_81 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9673
