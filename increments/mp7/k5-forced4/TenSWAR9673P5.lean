import TenSWAR9673Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9673

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_5 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, false), (8, false), (4, true), (5, false), (3, true), (0, true)]) 6
      (walkP (mulMask 10 H9673 T9673) [(0, false), (8, false), (4, true), (5, false), (3, true), (0, true)])
      (walkML (initML H9673) [(0, false), (8, false), (4, true), (5, false), (3, true), (0, true)])
      (walkML (initML T9673) [(0, false), (8, false), (4, true), (5, false), (3, true), (0, true)]) 6 true ptree_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_12 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true), (7, true), (5, false), (9, true), (4, true), (0, false), (5, false), (8, true), (3, false), (1, false), (9, false), (1, false), (2, true), (4, true), (5, false)]) 22
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true), (7, true), (5, false), (9, true), (4, true), (0, false), (5, false), (8, true), (3, false), (1, false), (9, false), (1, false), (2, true), (4, true), (5, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true), (7, true), (5, false), (9, true), (4, true), (0, false), (5, false), (8, true), (3, false), (1, false), (9, false), (1, false), (2, true), (4, true), (5, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true), (7, true), (5, false), (9, true), (4, true), (0, false), (5, false), (8, true), (3, false), (1, false), (9, false), (1, false), (2, true), (4, true), (5, false)]) 0 false ptree_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_19 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true), (4, false), (9, true), (0, false), (4, false), (8, true), (3, false), (2, false), (6, true), (9, false)]) 18
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true), (4, false), (9, true), (0, false), (4, false), (8, true), (3, false), (2, false), (6, true), (9, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true), (4, false), (9, true), (0, false), (4, false), (8, true), (3, false), (2, false), (6, true), (9, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true), (4, false), (9, true), (0, false), (4, false), (8, true), (3, false), (2, false), (6, true), (9, false)]) pcut_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_26 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, false), (4, true)]) 10
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, false), (4, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, false), (4, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, false), (4, true)]) pcut_26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_33 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false)]) 9
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false)]) 0 true ptree_33 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_40 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false)]) 18
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false)]) pcut_40 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_47 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false)]) 9
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false)]) pcut_47 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_54 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, true), (2, false), (7, false), (6, false), (8, false), (1, true), (3, true), (4, false), (0, true), (1, true), (2, false)]) 17
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, true), (2, false), (7, false), (6, false), (8, false), (1, true), (3, true), (4, false), (0, true), (1, true), (2, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, true), (2, false), (7, false), (6, false), (8, false), (1, true), (3, true), (4, false), (0, true), (1, true), (2, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, true), (2, false), (7, false), (6, false), (8, false), (1, true), (3, true), (4, false), (0, true), (1, true), (2, false)]) pcut_54 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_61 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false), (8, false)]) 10
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false), (8, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false), (8, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false), (8, false)]) pcut_61 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_68 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, false)]) 15
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, false)]) 3 false ptree_68 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_75 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, true)]) 14
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, true)]) 4 false ptree_75 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_82 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, false)]) 3
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, false)]) pcut_82 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9673
