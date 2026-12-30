import TenSWAR9667Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9667

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_8 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, false), (2, false), (1, false), (8, false)]) 5
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, false), (2, false), (1, false), (8, false)])
      (walkML (initML H9667) [(0, true), (3, false), (2, false), (1, false), (8, false)])
      (walkML (initML T9667) [(0, true), (3, false), (2, false), (1, false), (8, false)]) pcut_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_18 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false)]) 10
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false)]) 2 true ptree_18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_28 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, false), (6, true), (1, true), (0, true), (5, true), (5, true), (1, false), (2, true), (4, true), (3, false), (4, true), (7, true), (9, true), (8, true), (0, true), (6, true), (7, true), (9, true)]) 24
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, false), (6, true), (1, true), (0, true), (5, true), (5, true), (1, false), (2, true), (4, true), (3, false), (4, true), (7, true), (9, true), (8, true), (0, true), (6, true), (7, true), (9, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, false), (6, true), (1, true), (0, true), (5, true), (5, true), (1, false), (2, true), (4, true), (3, false), (4, true), (7, true), (9, true), (8, true), (0, true), (6, true), (7, true), (9, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, false), (6, true), (1, true), (0, true), (5, true), (5, true), (1, false), (2, true), (4, true), (3, false), (4, true), (7, true), (9, true), (8, true), (0, true), (6, true), (7, true), (9, true)]) 2 false ptree_28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_38 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false)]) 9
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false)]) 5 false ptree_38 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_48 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true), (3, false), (4, false), (9, false), (1, true), (2, false), (4, false), (5, true), (6, true), (0, true), (5, true)]) 24
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true), (3, false), (4, false), (9, false), (1, true), (2, false), (4, false), (5, true), (6, true), (0, true), (5, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true), (3, false), (4, false), (9, false), (1, true), (2, false), (4, false), (5, true), (6, true), (0, true), (5, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true), (3, false), (4, false), (9, false), (1, true), (2, false), (4, false), (5, true), (6, true), (0, true), (5, true)]) 3 false ptree_48 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_58 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true)]) 8
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true)]) pcut_58 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_68 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true)]) 16
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true)]) pcut_68 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_78 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false)]) 15
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false)]) pcut_78 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_88 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false), (6, false), (0, true), (1, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, true), (1, false), (2, false), (5, false), (7, true), (8, true), (9, true)]) 31
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false), (6, false), (0, true), (1, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, true), (1, false), (2, false), (5, false), (7, true), (8, true), (9, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false), (6, false), (0, true), (1, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, true), (1, false), (2, false), (5, false), (7, true), (8, true), (9, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false), (6, false), (0, true), (1, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, true), (1, false), (2, false), (5, false), (7, true), (8, true), (9, true)]) 4 false ptree_88 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_98 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true), (7, true)]) 11
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true), (7, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true), (7, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true), (7, true)]) pcut_98 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_108 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, false), (8, false), (9, false), (1, true), (4, true), (5, true), (5, true), (5, true), (8, false), (8, false), (9, false), (9, false), (0, true), (2, true), (1, true), (3, true), (4, true)]) 28
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, false), (8, false), (9, false), (1, true), (4, true), (5, true), (5, true), (5, true), (8, false), (8, false), (9, false), (9, false), (0, true), (2, true), (1, true), (3, true), (4, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, false), (8, false), (9, false), (1, true), (4, true), (5, true), (5, true), (5, true), (8, false), (8, false), (9, false), (9, false), (0, true), (2, true), (1, true), (3, true), (4, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, false), (8, false), (9, false), (1, true), (4, true), (5, true), (5, true), (5, true), (8, false), (8, false), (9, false), (9, false), (0, true), (2, true), (1, true), (3, true), (4, true)]) 5 true ptree_108 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_118 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, false)]) 11
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, false)]) 4 true ptree_118 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_128 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, true)]) 8
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, true)]) 7 true ptree_128 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9667
