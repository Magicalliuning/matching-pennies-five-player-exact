import TenSWAR9667Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9667

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_2 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, false), (2, false), (0, true), (1, true)]) 4
      (walkP (mulMask 10 H9667 T9667) [(0, false), (2, false), (0, true), (1, true)])
      (walkML (initML H9667) [(0, false), (2, false), (0, true), (1, true)])
      (walkML (initML T9667) [(0, false), (2, false), (0, true), (1, true)]) pcut_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_12 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (7, false)]) 5
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, false), (7, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, false), (7, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, false), (7, false)]) 7 true ptree_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_22 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true), (9, false), (4, false), (1, true)]) 17
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true), (9, false), (4, false), (1, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true), (9, false), (4, false), (1, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true), (9, false), (4, false), (1, true)]) pcut_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_32 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false), (5, true), (3, false), (1, true), (5, false), (2, false), (4, false), (7, false), (0, true), (2, false), (4, false), (6, true), (8, true), (9, true), (3, true), (8, true), (5, true), (0, true), (1, true), (2, false), (4, false), (6, true), (9, true)]) 31
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false), (5, true), (3, false), (1, true), (5, false), (2, false), (4, false), (7, false), (0, true), (2, false), (4, false), (6, true), (8, true), (9, true), (3, true), (8, true), (5, true), (0, true), (1, true), (2, false), (4, false), (6, true), (9, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false), (5, true), (3, false), (1, true), (5, false), (2, false), (4, false), (7, false), (0, true), (2, false), (4, false), (6, true), (8, true), (9, true), (3, true), (8, true), (5, true), (0, true), (1, true), (2, false), (4, false), (6, true), (9, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false), (5, true), (3, false), (1, true), (5, false), (2, false), (4, false), (7, false), (0, true), (2, false), (4, false), (6, true), (8, true), (9, true), (3, true), (8, true), (5, true), (0, true), (1, true), (2, false), (4, false), (6, true), (9, true)]) 7 true ptree_32 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_42 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, true)]) 9
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, true)]) 4 true ptree_42 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_52 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true)]) 11
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true)]) 0 true ptree_52 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_62 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, true), (8, false), (9, false), (9, true), (0, false), (3, false), (1, true), (1, true), (1, true)]) 38
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, true), (8, false), (9, false), (9, true), (0, false), (3, false), (1, true), (1, true), (1, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, true), (8, false), (9, false), (9, true), (0, false), (3, false), (1, true), (1, true), (1, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, true), (8, false), (9, false), (9, true), (0, false), (3, false), (1, true), (1, true), (1, true)]) 2 false ptree_62 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_72 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, true), (9, true), (3, false), (5, false), (6, true), (8, true), (9, true), (3, true), (0, true), (1, false), (2, false), (4, false), (6, true), (8, true), (5, false), (5, true), (3, false), (7, false), (0, true), (0, true), (0, true)]) 38
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, true), (9, true), (3, false), (5, false), (6, true), (8, true), (9, true), (3, true), (0, true), (1, false), (2, false), (4, false), (6, true), (8, true), (5, false), (5, true), (3, false), (7, false), (0, true), (0, true), (0, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, true), (9, true), (3, false), (5, false), (6, true), (8, true), (9, true), (3, true), (0, true), (1, false), (2, false), (4, false), (6, true), (8, true), (5, false), (5, true), (3, false), (7, false), (0, true), (0, true), (0, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, true), (9, true), (3, false), (5, false), (6, true), (8, true), (9, true), (3, true), (0, true), (1, false), (2, false), (4, false), (6, true), (8, true), (5, false), (5, true), (3, false), (7, false), (0, true), (0, true), (0, true)]) 1 false ptree_72 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_82 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false)]) 12
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false)]) pcut_82 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_92 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true)]) 9
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true)]) pcut_92 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_102 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, false), (9, true), (5, false), (1, false), (1, false), (4, true), (5, false), (5, false), (8, true), (8, true), (8, true), (9, true), (0, true)]) 24
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, false), (9, true), (5, false), (1, false), (1, false), (4, true), (5, false), (5, false), (8, true), (8, true), (8, true), (9, true), (0, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, false), (9, true), (5, false), (1, false), (1, false), (4, true), (5, false), (5, false), (8, true), (8, true), (8, true), (9, true), (0, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, false), (9, true), (5, false), (1, false), (1, false), (4, true), (5, false), (5, false), (8, true), (8, true), (8, true), (9, true), (0, true)]) 2 false ptree_102 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_112 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, true), (8, false), (9, false), (5, true), (1, true), (4, false), (5, true), (5, true), (8, false), (8, false), (9, false), (9, false), (0, true), (2, true), (1, true), (3, true), (4, false), (5, true), (6, true), (8, false), (9, false), (7, true), (0, false), (2, false), (7, false), (1, true), (1, true), (1, true), (3, true)]) 40
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, true), (8, false), (9, false), (5, true), (1, true), (4, false), (5, true), (5, true), (8, false), (8, false), (9, false), (9, false), (0, true), (2, true), (1, true), (3, true), (4, false), (5, true), (6, true), (8, false), (9, false), (7, true), (0, false), (2, false), (7, false), (1, true), (1, true), (1, true), (3, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, true), (8, false), (9, false), (5, true), (1, true), (4, false), (5, true), (5, true), (8, false), (8, false), (9, false), (9, false), (0, true), (2, true), (1, true), (3, true), (4, false), (5, true), (6, true), (8, false), (9, false), (7, true), (0, false), (2, false), (7, false), (1, true), (1, true), (1, true), (3, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, true), (8, false), (9, false), (5, true), (1, true), (4, false), (5, true), (5, true), (8, false), (8, false), (9, false), (9, false), (0, true), (2, true), (1, true), (3, true), (4, false), (5, true), (6, true), (8, false), (9, false), (7, true), (0, false), (2, false), (7, false), (1, true), (1, true), (1, true), (3, true)]) 3 true ptree_112 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_122 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, true)]) 10
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, true)]) pcut_122 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_132 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, false)]) 4
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, false)]) pcut_132 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9667
