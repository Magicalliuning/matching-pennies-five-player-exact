import TenSWAR9667Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9667

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_1 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, false), (2, false), (0, true), (1, true), (5, true)]) 5
      (walkP (mulMask 10 H9667 T9667) [(0, false), (2, false), (0, true), (1, true), (5, true)])
      (walkML (initML H9667) [(0, false), (2, false), (0, true), (1, true), (5, true)])
      (walkML (initML T9667) [(0, false), (2, false), (0, true), (1, true), (5, true)]) pcut_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_11 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, false), (2, false), (1, true)]) 4
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, false), (2, false), (1, true)])
      (walkML (initML H9667) [(0, true), (3, false), (2, false), (1, true)])
      (walkML (initML T9667) [(0, true), (3, false), (2, false), (1, true)]) 9 false ptree_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_21 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true), (9, false), (4, false), (1, true), (5, true), (8, true), (4, true), (9, true)]) 21
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true), (9, false), (4, false), (1, true), (5, true), (8, true), (4, true), (9, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true), (9, false), (4, false), (1, true), (5, true), (8, true), (4, true), (9, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true), (9, false), (4, false), (1, true), (5, true), (8, true), (4, true), (9, true)]) pcut_21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_31 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, false), (6, true), (1, true)]) 9
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, false), (6, true), (1, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, false), (6, true), (1, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, false), (6, true), (1, true)]) pcut_31 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_41 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, true), (4, false), (6, false)]) 11
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, true), (4, false), (6, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, true), (4, false), (6, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, true), (4, false), (6, false)]) pcut_41 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_51 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true), (3, false)]) 15
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true), (3, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true), (3, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true), (3, false)]) pcut_51 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_61 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, true), (5, true), (3, false), (1, true), (2, false), (4, false), (6, true), (7, true), (8, false), (9, true), (3, true), (0, false), (9, false), (1, true), (1, true), (1, true)]) 38
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, true), (5, true), (3, false), (1, true), (2, false), (4, false), (6, true), (7, true), (8, false), (9, true), (3, true), (0, false), (9, false), (1, true), (1, true), (1, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, true), (5, true), (3, false), (1, true), (2, false), (4, false), (6, true), (7, true), (8, false), (9, true), (3, true), (0, false), (9, false), (1, true), (1, true), (1, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, true), (5, true), (3, false), (1, true), (2, false), (4, false), (6, true), (7, true), (8, false), (9, true), (3, true), (0, false), (9, false), (1, true), (1, true), (1, true)]) 2 false ptree_61 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_71 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, true), (9, true), (3, false), (5, false), (6, true), (8, true), (9, true), (3, false), (0, true), (1, false), (2, false), (4, false), (6, true), (8, true), (5, true), (3, true), (5, false), (7, false), (0, true), (0, true), (0, true)]) 38
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, true), (9, true), (3, false), (5, false), (6, true), (8, true), (9, true), (3, false), (0, true), (1, false), (2, false), (4, false), (6, true), (8, true), (5, true), (3, true), (5, false), (7, false), (0, true), (0, true), (0, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, true), (9, true), (3, false), (5, false), (6, true), (8, true), (9, true), (3, false), (0, true), (1, false), (2, false), (4, false), (6, true), (8, true), (5, true), (3, true), (5, false), (7, false), (0, true), (0, true), (0, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, true), (9, true), (3, false), (5, false), (6, true), (8, true), (9, true), (3, false), (0, true), (1, false), (2, false), (4, false), (6, true), (8, true), (5, true), (3, true), (5, false), (7, false), (0, true), (0, true), (0, true)]) 1 false ptree_71 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_81 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, true)]) 13
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, true)]) 1 false ptree_81 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_91 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true)]) 11
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true)]) 4 true ptree_91 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_101 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, false), (9, true), (5, false), (1, false), (1, false), (4, true), (5, false), (5, false), (8, true), (8, true), (8, true), (9, true), (0, true), (2, true), (1, false), (3, true), (4, true), (5, false), (6, true), (8, true), (9, true)]) 32
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, false), (9, true), (5, false), (1, false), (1, false), (4, true), (5, false), (5, false), (8, true), (8, true), (8, true), (9, true), (0, true), (2, true), (1, false), (3, true), (4, true), (5, false), (6, true), (8, true), (9, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, false), (9, true), (5, false), (1, false), (1, false), (4, true), (5, false), (5, false), (8, true), (8, true), (8, true), (9, true), (0, true), (2, true), (1, false), (3, true), (4, true), (5, false), (6, true), (8, true), (9, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, false), (9, true), (5, false), (1, false), (1, false), (4, true), (5, false), (5, false), (8, true), (8, true), (8, true), (9, true), (0, true), (2, true), (1, false), (3, true), (4, true), (5, false), (6, true), (8, true), (9, true)]) 7 true ptree_101 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_111 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, true), (8, false), (9, false), (5, true), (1, true), (4, false), (5, true), (5, true), (8, false), (8, false), (9, false), (9, false), (0, true), (2, true), (1, true), (3, true), (4, false), (5, true), (6, true), (8, false), (9, false), (7, false)]) 33
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, true), (8, false), (9, false), (5, true), (1, true), (4, false), (5, true), (5, true), (8, false), (8, false), (9, false), (9, false), (0, true), (2, true), (1, true), (3, true), (4, false), (5, true), (6, true), (8, false), (9, false), (7, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, true), (8, false), (9, false), (5, true), (1, true), (4, false), (5, true), (5, true), (8, false), (8, false), (9, false), (9, false), (0, true), (2, true), (1, true), (3, true), (4, false), (5, true), (6, true), (8, false), (9, false), (7, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, true), (8, false), (9, false), (5, true), (1, true), (4, false), (5, true), (5, true), (8, false), (8, false), (9, false), (9, false), (0, true), (2, true), (1, true), (3, true), (4, false), (5, true), (6, true), (8, false), (9, false), (7, false)]) 7 true ptree_111 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_121 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, true)]) 10
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, true)]) 4 false ptree_121 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_131 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false)]) 5
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false)]) pcut_131 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9667
