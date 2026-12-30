import TenSWAR9673Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9673

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_6 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, false), (8, false), (4, true), (5, true), (3, true), (0, true), (1, true)]) 7
      (walkP (mulMask 10 H9673 T9673) [(0, false), (8, false), (4, true), (5, true), (3, true), (0, true), (1, true)])
      (walkML (initML H9673) [(0, false), (8, false), (4, true), (5, true), (3, true), (0, true), (1, true)])
      (walkML (initML T9673) [(0, false), (8, false), (4, true), (5, true), (3, true), (0, true), (1, true)]) 2 true ptree_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_13 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true), (7, true), (5, false), (9, true), (4, true), (0, false), (5, false), (8, true), (3, false), (1, false), (9, false)]) 18
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true), (7, true), (5, false), (9, true), (4, true), (0, false), (5, false), (8, true), (3, false), (1, false), (9, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true), (7, true), (5, false), (9, true), (4, true), (0, false), (5, false), (8, true), (3, false), (1, false), (9, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true), (7, true), (5, false), (9, true), (4, true), (0, false), (5, false), (8, true), (3, false), (1, false), (9, false)]) pcut_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_20 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true), (4, false), (9, true), (0, false), (4, false), (8, true)]) 14
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true), (4, false), (9, true), (0, false), (4, false), (8, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true), (4, false), (9, true), (0, false), (4, false), (8, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true), (4, false), (9, true), (0, false), (4, false), (8, true)]) pcut_20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_27 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, true)]) 9
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, true)]) 0 false ptree_27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_34 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, false), (2, true), (3, true), (4, true), (7, true), (1, true), (5, false), (8, false), (9, false), (6, true), (0, true), (1, false), (6, false), (2, true)]) 36
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, false), (2, true), (3, true), (4, true), (7, true), (1, true), (5, false), (8, false), (9, false), (6, true), (0, true), (1, false), (6, false), (2, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, false), (2, true), (3, true), (4, true), (7, true), (1, true), (5, false), (8, false), (9, false), (6, true), (0, true), (1, false), (6, false), (2, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, false), (2, true), (3, true), (4, true), (7, true), (1, true), (5, false), (8, false), (9, false), (6, true), (0, true), (1, false), (6, false), (2, true)]) 2 true ptree_34 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_41 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true)]) 16
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true)]) pcut_41 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_48 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false)]) 8
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false)]) pcut_48 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_55 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, true), (2, false)]) 8
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, true), (2, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, true), (2, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, true), (2, false)]) 7 true ptree_55 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_62 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, true), (6, true), (8, false)]) 11
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, true), (6, true), (8, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, true), (6, true), (8, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, true), (6, true), (8, false)]) 7 false ptree_62 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_69 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true), (3, true), (1, false), (2, true), (5, false), (4, true), (9, false), (1, false), (1, false), (1, false), (2, true), (2, true), (4, true), (4, true), (5, false), (5, false), (5, false), (9, true), (0, false), (3, false), (9, false), (1, false)]) 36
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true), (3, true), (1, false), (2, true), (5, false), (4, true), (9, false), (1, false), (1, false), (1, false), (2, true), (2, true), (4, true), (4, true), (5, false), (5, false), (5, false), (9, true), (0, false), (3, false), (9, false), (1, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true), (3, true), (1, false), (2, true), (5, false), (4, true), (9, false), (1, false), (1, false), (1, false), (2, true), (2, true), (4, true), (4, true), (5, false), (5, false), (5, false), (9, true), (0, false), (3, false), (9, false), (1, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true), (3, true), (1, false), (2, true), (5, false), (4, true), (9, false), (1, false), (1, false), (1, false), (2, true), (2, true), (4, true), (4, true), (5, false), (5, false), (5, false), (9, true), (0, false), (3, false), (9, false), (1, false)]) 1 false ptree_69 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_76 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, true)]) 14
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, true)]) pcut_76 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_83 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, false)]) 1
      (walkP (mulMask 10 H9673 T9673) [(0, false)])
      (walkML (initML H9673) [(0, false)])
      (walkML (initML T9673) [(0, false)]) pcut_83 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9673
