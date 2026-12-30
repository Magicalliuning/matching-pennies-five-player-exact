import TenSWAR9673Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9673

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, false), (8, false), (4, false), (5, false), (3, true), (6, true), (7, true), (4, true), (0, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, true), (9, true)]) 21
      (walkP (mulMask 10 H9673 T9673) [(0, false), (8, false), (4, false), (5, false), (3, true), (6, true), (7, true), (4, true), (0, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, true), (9, true)])
      (walkML (initML H9673) [(0, false), (8, false), (4, false), (5, false), (3, true), (6, true), (7, true), (4, true), (0, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, true), (9, true)])
      (walkML (initML T9673) [(0, false), (8, false), (4, false), (5, false), (3, true), (6, true), (7, true), (4, true), (0, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, true), (9, true)]) 4 true ptree_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, false), (8, false), (9, false), (2, true), (1, true)]) 7
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, false), (8, false), (9, false), (2, true), (1, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, false), (8, false), (9, false), (2, true), (1, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, false), (8, false), (9, false), (2, true), (1, true)]) 5 true ptree_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_15 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true)]) 8
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true)]) pcut_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_22 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true)]) 8
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true)]) pcut_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_29 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false), (0, false), (1, false), (6, false), (3, true), (4, true), (9, false), (2, true), (5, true), (7, true), (8, false), (8, false), (9, false), (9, false), (0, true), (4, true)]) 24
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false), (0, false), (1, false), (6, false), (3, true), (4, true), (9, false), (2, true), (5, true), (7, true), (8, false), (8, false), (9, false), (9, false), (0, true), (4, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false), (0, false), (1, false), (6, false), (3, true), (4, true), (9, false), (2, true), (5, true), (7, true), (8, false), (8, false), (9, false), (9, false), (0, true), (4, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false), (0, false), (1, false), (6, false), (3, true), (4, true), (9, false), (2, true), (5, true), (7, true), (8, false), (8, false), (9, false), (9, false), (0, true), (4, true)]) 1 false ptree_29 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_36 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, true), (8, false), (9, false), (6, false), (6, true), (0, false), (1, false), (2, true)]) 36
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, true), (8, false), (9, false), (6, false), (6, true), (0, false), (1, false), (2, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, true), (8, false), (9, false), (6, false), (6, true), (0, false), (1, false), (2, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, true), (8, false), (9, false), (6, false), (6, true), (0, false), (1, false), (2, true)]) 2 true ptree_36 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_43 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false)]) 15
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false)]) pcut_43 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_50 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, false), (2, true), (6, false), (8, false), (2, true), (4, true), (4, true), (5, false), (1, false), (5, false), (9, true), (7, false), (0, true), (1, false), (2, true), (3, true), (4, true), (5, false), (6, true), (7, true), (0, true), (1, false), (2, true), (3, true), (4, true), (5, false), (9, true)]) 33
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, false), (2, true), (6, false), (8, false), (2, true), (4, true), (4, true), (5, false), (1, false), (5, false), (9, true), (7, false), (0, true), (1, false), (2, true), (3, true), (4, true), (5, false), (6, true), (7, true), (0, true), (1, false), (2, true), (3, true), (4, true), (5, false), (9, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, false), (2, true), (6, false), (8, false), (2, true), (4, true), (4, true), (5, false), (1, false), (5, false), (9, true), (7, false), (0, true), (1, false), (2, true), (3, true), (4, true), (5, false), (6, true), (7, true), (0, true), (1, false), (2, true), (3, true), (4, true), (5, false), (9, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, false), (2, true), (6, false), (8, false), (2, true), (4, true), (4, true), (5, false), (1, false), (5, false), (9, true), (7, false), (0, true), (1, false), (2, true), (3, true), (4, true), (5, false), (6, true), (7, true), (0, true), (1, false), (2, true), (3, true), (4, true), (5, false), (9, true)]) 8 true ptree_50 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_57 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false), (8, false), (0, true), (3, true), (0, true), (3, true), (6, true), (7, true), (1, true), (1, true), (1, true), (2, false), (2, false), (2, false), (4, false), (4, false)]) 24
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false), (8, false), (0, true), (3, true), (0, true), (3, true), (6, true), (7, true), (1, true), (1, true), (1, true), (2, false), (2, false), (2, false), (4, false), (4, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false), (8, false), (0, true), (3, true), (0, true), (3, true), (6, true), (7, true), (1, true), (1, true), (1, true), (2, false), (2, false), (2, false), (4, false), (4, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false), (8, false), (0, true), (3, true), (0, true), (3, true), (6, true), (7, true), (1, true), (1, true), (1, true), (2, false), (2, false), (2, false), (4, false), (4, false)]) 4 false ptree_57 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_64 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, false), (7, true)]) 11
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, false), (7, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, false), (7, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, false), (7, true)]) 8 false ptree_64 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_71 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true), (3, true), (1, true), (4, false), (5, true), (9, false), (1, true), (1, true), (2, false), (2, false), (2, false), (2, false), (4, false), (4, false), (4, false), (5, true), (5, true), (9, true), (0, false), (3, false), (9, false), (1, true)]) 36
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true), (3, true), (1, true), (4, false), (5, true), (9, false), (1, true), (1, true), (2, false), (2, false), (2, false), (2, false), (4, false), (4, false), (4, false), (5, true), (5, true), (9, true), (0, false), (3, false), (9, false), (1, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true), (3, true), (1, true), (4, false), (5, true), (9, false), (1, true), (1, true), (2, false), (2, false), (2, false), (2, false), (4, false), (4, false), (4, false), (5, true), (5, true), (9, true), (0, false), (3, false), (9, false), (1, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true), (3, true), (1, true), (4, false), (5, true), (9, false), (1, true), (1, true), (2, false), (2, false), (2, false), (2, false), (4, false), (4, false), (4, false), (5, true), (5, true), (9, true), (0, false), (3, false), (9, false), (1, true)]) 1 true ptree_71 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_78 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, false)]) 10
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, false)]) pcut_78 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9673
