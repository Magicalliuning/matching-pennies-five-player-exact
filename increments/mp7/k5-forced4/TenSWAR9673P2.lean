import TenSWAR9673Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9673

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_2 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, false), (8, false), (4, false), (5, false), (3, true), (6, true), (7, true), (4, true), (0, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true)]) 15
      (walkP (mulMask 10 H9673 T9673) [(0, false), (8, false), (4, false), (5, false), (3, true), (6, true), (7, true), (4, true), (0, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true)])
      (walkML (initML H9673) [(0, false), (8, false), (4, false), (5, false), (3, true), (6, true), (7, true), (4, true), (0, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true)])
      (walkML (initML T9673) [(0, false), (8, false), (4, false), (5, false), (3, true), (6, true), (7, true), (4, true), (0, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true)]) pcut_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_9 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, false), (8, false), (9, false), (2, true)]) 6
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, false), (8, false), (9, false), (2, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, false), (8, false), (9, false), (2, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, false), (8, false), (9, false), (2, true)]) pcut_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_16 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false)]) 6
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false)]) 2 false ptree_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_23 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, false), (4, true), (0, false), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (3, true), (6, true), (7, true), (9, true), (4, false)]) 22
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, false), (4, true), (0, false), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (3, true), (6, true), (7, true), (9, true), (4, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, false), (4, true), (0, false), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (3, true), (6, true), (7, true), (9, true), (4, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, false), (4, true), (0, false), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (3, true), (6, true), (7, true), (9, true), (4, false)]) 5 false ptree_23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_30 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false), (0, false), (1, false), (6, false), (3, true), (4, true), (9, false), (2, true), (5, true), (7, true), (8, false), (8, false), (9, false), (9, false)]) 22
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false), (0, false), (1, false), (6, false), (3, true), (4, true), (9, false), (2, true), (5, true), (7, true), (8, false), (8, false), (9, false), (9, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false), (0, false), (1, false), (6, false), (3, true), (4, true), (9, false), (2, true), (5, true), (7, true), (8, false), (8, false), (9, false), (9, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false), (0, false), (1, false), (6, false), (3, true), (4, true), (9, false), (2, true), (5, true), (7, true), (8, false), (8, false), (9, false), (9, false)]) 0 false ptree_30 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_37 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, true), (8, false), (9, false), (6, true), (0, false), (1, false), (6, false), (2, true), (2, true), (2, true), (3, true), (3, true), (3, true), (4, true), (4, true), (4, true), (5, false), (7, true), (7, true), (7, true), (8, false), (8, false), (8, false), (9, false), (9, false), (9, false)]) 54
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, true), (8, false), (9, false), (6, true), (0, false), (1, false), (6, false), (2, true), (2, true), (2, true), (3, true), (3, true), (3, true), (4, true), (4, true), (4, true), (5, false), (7, true), (7, true), (7, true), (8, false), (8, false), (8, false), (9, false), (9, false), (9, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, true), (8, false), (9, false), (6, true), (0, false), (1, false), (6, false), (2, true), (2, true), (2, true), (3, true), (3, true), (3, true), (4, true), (4, true), (4, true), (5, false), (7, true), (7, true), (7, true), (8, false), (8, false), (8, false), (9, false), (9, false), (9, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, true), (8, false), (9, false), (6, true), (0, false), (1, false), (6, false), (2, true), (2, true), (2, true), (3, true), (3, true), (3, true), (4, true), (4, true), (4, true), (5, false), (7, true), (7, true), (7, true), (8, false), (8, false), (8, false), (9, false), (9, false), (9, false)]) 0 false ptree_37 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_44 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false)]) 13
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false)]) 9 true ptree_44 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_51 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, false), (2, true), (6, false), (8, false), (2, true), (4, true), (4, true), (5, false), (1, false), (5, false), (9, true), (7, false), (0, true)]) 19
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, false), (2, true), (6, false), (8, false), (2, true), (4, true), (4, true), (5, false), (1, false), (5, false), (9, true), (7, false), (0, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, false), (2, true), (6, false), (8, false), (2, true), (4, true), (4, true), (5, false), (1, false), (5, false), (9, true), (7, false), (0, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, false), (2, true), (6, false), (8, false), (2, true), (4, true), (4, true), (5, false), (1, false), (5, false), (9, true), (7, false), (0, true)]) pcut_51 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_58 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false), (8, false), (0, true), (3, true), (0, true), (3, true)]) 14
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false), (8, false), (0, true), (3, true), (0, true), (3, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false), (8, false), (0, true), (3, true), (0, true), (3, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false), (8, false), (0, true), (3, true), (0, true), (3, true)]) 6 false ptree_58 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_65 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, false), (3, true), (4, false), (5, true), (9, false), (1, true), (1, true), (1, true), (2, false), (2, false), (2, false), (2, false), (4, false), (4, false), (4, false), (5, true), (5, true), (9, true), (0, true), (3, false), (9, false)]) 35
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, false), (3, true), (4, false), (5, true), (9, false), (1, true), (1, true), (1, true), (2, false), (2, false), (2, false), (2, false), (4, false), (4, false), (4, false), (5, true), (5, true), (9, true), (0, true), (3, false), (9, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, false), (3, true), (4, false), (5, true), (9, false), (1, true), (1, true), (1, true), (2, false), (2, false), (2, false), (2, false), (4, false), (4, false), (4, false), (5, true), (5, true), (9, true), (0, true), (3, false), (9, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, false), (3, true), (4, false), (5, true), (9, false), (1, true), (1, true), (1, true), (2, false), (2, false), (2, false), (2, false), (4, false), (4, false), (4, false), (5, true), (5, true), (9, true), (0, true), (3, false), (9, false)]) 1 true ptree_65 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_72 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true), (3, true), (1, true), (4, false), (5, true), (9, false), (1, true), (1, true), (2, false), (2, false), (2, false), (2, false), (4, false), (4, false), (4, false), (5, true), (5, true)]) 31
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true), (3, true), (1, true), (4, false), (5, true), (9, false), (1, true), (1, true), (2, false), (2, false), (2, false), (2, false), (4, false), (4, false), (4, false), (5, true), (5, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true), (3, true), (1, true), (4, false), (5, true), (9, false), (1, true), (1, true), (2, false), (2, false), (2, false), (2, false), (4, false), (4, false), (4, false), (5, true), (5, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true), (3, true), (1, true), (4, false), (5, true), (9, false), (1, true), (1, true), (2, false), (2, false), (2, false), (2, false), (4, false), (4, false), (4, false), (5, true), (5, true)]) 9 false ptree_72 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_79 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true)]) 8
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true)]) pcut_79 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9673
