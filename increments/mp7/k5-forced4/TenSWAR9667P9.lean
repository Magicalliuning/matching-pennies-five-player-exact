import TenSWAR9667Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9667

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, false), (2, false), (1, true), (9, true), (8, true), (5, true), (7, true), (3, true), (6, true)]) 10
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, false), (2, false), (1, true), (9, true), (8, true), (5, true), (7, true), (3, true), (6, true)])
      (walkML (initML H9667) [(0, true), (3, false), (2, false), (1, true), (9, true), (8, true), (5, true), (7, true), (3, true), (6, true)])
      (walkML (initML T9667) [(0, true), (3, false), (2, false), (1, true), (9, true), (8, true), (5, true), (7, true), (3, true), (6, true)]) 1 false ptree_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_19 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false)]) 11
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false)]) 2 true ptree_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_29 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, false), (6, true), (1, true), (0, true), (5, true), (5, true), (1, false), (2, true)]) 14
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, false), (6, true), (1, true), (0, true), (5, true), (5, true), (1, false), (2, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, false), (6, true), (1, true), (0, true), (5, true), (5, true), (1, false), (2, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, false), (6, true), (1, true), (0, true), (5, true), (5, true), (1, false), (2, true)]) pcut_29 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_39 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, true), (4, false), (6, false), (3, false), (5, false), (0, true), (1, false), (1, false), (2, true), (5, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, true), (1, false), (2, true), (5, false), (7, true), (8, true), (9, true)]) 31
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, true), (4, false), (6, false), (3, false), (5, false), (0, true), (1, false), (1, false), (2, true), (5, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, true), (1, false), (2, true), (5, false), (7, true), (8, true), (9, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, true), (4, false), (6, false), (3, false), (5, false), (0, true), (1, false), (1, false), (2, true), (5, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, true), (1, false), (2, true), (5, false), (7, true), (8, true), (9, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, true), (4, false), (6, false), (3, false), (5, false), (0, true), (1, false), (1, false), (2, true), (5, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, true), (1, false), (2, true), (5, false), (7, true), (8, true), (9, true)]) 4 true ptree_39 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_49 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true), (3, false), (4, false), (9, false), (1, true), (2, false), (4, false), (5, true), (6, true)]) 22
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true), (3, false), (4, false), (9, false), (1, true), (2, false), (4, false), (5, true), (6, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true), (3, false), (4, false), (9, false), (1, true), (2, false), (4, false), (5, true), (6, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true), (3, false), (4, false), (9, false), (1, true), (2, false), (4, false), (5, true), (6, true)]) 0 false ptree_49 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_59 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, false), (9, true)]) 9
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, false), (9, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, false), (9, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, false), (9, true)]) 0 false ptree_59 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_69 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, false), (9, true), (3, false), (5, false), (0, true), (6, true), (6, true), (8, true), (8, true), (9, true), (3, true), (1, false), (2, false), (4, false), (5, true), (7, true), (3, false), (5, false), (0, true), (0, true), (0, true)]) 38
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, false), (9, true), (3, false), (5, false), (0, true), (6, true), (6, true), (8, true), (8, true), (9, true), (3, true), (1, false), (2, false), (4, false), (5, true), (7, true), (3, false), (5, false), (0, true), (0, true), (0, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, false), (9, true), (3, false), (5, false), (0, true), (6, true), (6, true), (8, true), (8, true), (9, true), (3, true), (1, false), (2, false), (4, false), (5, true), (7, true), (3, false), (5, false), (0, true), (0, true), (0, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, false), (9, true), (3, false), (5, false), (0, true), (6, true), (6, true), (8, true), (8, true), (9, true), (3, true), (1, false), (2, false), (4, false), (5, true), (7, true), (3, false), (5, false), (0, true), (0, true), (0, true)]) 1 false ptree_69 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_79 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, true)]) 14
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, true)]) 0 true ptree_79 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_89 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false), (6, false), (0, true), (1, false), (5, false), (7, true), (8, true), (9, true), (3, false)]) 23
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false), (6, false), (0, true), (1, false), (5, false), (7, true), (8, true), (9, true), (3, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false), (6, false), (0, true), (1, false), (5, false), (7, true), (8, true), (9, true), (3, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false), (6, false), (0, true), (1, false), (5, false), (7, true), (8, true), (9, true), (3, false)]) pcut_89 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_99 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true)]) 9
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true)]) pcut_99 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_109 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, false), (8, false), (9, false), (1, true), (4, true), (5, true), (5, true), (5, true), (8, false), (8, false), (9, false), (9, false)]) 23
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, false), (8, false), (9, false), (1, true), (4, true), (5, true), (5, true), (5, true), (8, false), (8, false), (9, false), (9, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, false), (8, false), (9, false), (1, true), (4, true), (5, true), (5, true), (5, true), (8, false), (8, false), (9, false), (9, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, false), (8, false), (9, false), (1, true), (4, true), (5, true), (5, true), (5, true), (8, false), (8, false), (9, false), (9, false)]) pcut_109 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_119 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, true)]) 11
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, true)]) 4 false ptree_119 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_129 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false)]) 8
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false)]) pcut_129 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9667
