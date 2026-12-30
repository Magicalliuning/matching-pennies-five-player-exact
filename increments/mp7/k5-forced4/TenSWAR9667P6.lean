import TenSWAR9667Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9667

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_6 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, false), (2, false), (1, false), (8, false), (6, true), (7, true)]) 7
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, false), (2, false), (1, false), (8, false), (6, true), (7, true)])
      (walkML (initML H9667) [(0, true), (3, false), (2, false), (1, false), (8, false), (6, true), (7, true)])
      (walkML (initML T9667) [(0, true), (3, false), (2, false), (1, false), (8, false), (6, true), (7, true)]) 1 false ptree_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_16 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, false), (0, true), (3, true), (6, true)]) 12
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, false), (0, true), (3, true), (6, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, false), (0, true), (3, true), (6, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, false), (0, true), (3, true), (6, true)]) 1 false ptree_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_26 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true)]) 9
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true)]) pcut_26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_36 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false), (5, true), (3, false), (1, true)]) 12
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false), (5, true), (3, false), (1, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false), (5, true), (3, false), (1, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false), (5, true), (3, false), (1, true)]) 5 true ptree_36 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_46 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, false)]) 8
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, false)]) 4 false ptree_46 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_56 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, true), (9, false), (5, true), (3, false), (2, true), (8, false)]) 14
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, true), (9, false), (5, true), (3, false), (2, true), (8, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, true), (9, false), (5, true), (3, false), (2, true), (8, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, true), (9, false), (5, true), (3, false), (2, true), (8, false)]) 4 true ptree_56 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_66 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, false)]) 23
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, false)]) pcut_66 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_76 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false)]) 16
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false)]) 7 true ptree_76 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_86 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false), (6, false), (0, true), (1, false), (5, false), (7, true), (8, true), (9, true), (3, false), (0, true), (2, false), (7, true), (8, true), (9, true), (4, true), (1, false), (5, false), (6, true), (3, true), (4, false), (6, false), (0, true), (0, true)]) 37
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false), (6, false), (0, true), (1, false), (5, false), (7, true), (8, true), (9, true), (3, false), (0, true), (2, false), (7, true), (8, true), (9, true), (4, true), (1, false), (5, false), (6, true), (3, true), (4, false), (6, false), (0, true), (0, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false), (6, false), (0, true), (1, false), (5, false), (7, true), (8, true), (9, true), (3, false), (0, true), (2, false), (7, true), (8, true), (9, true), (4, true), (1, false), (5, false), (6, true), (3, true), (4, false), (6, false), (0, true), (0, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false), (6, false), (0, true), (1, false), (5, false), (7, true), (8, true), (9, true), (3, false), (0, true), (2, false), (7, true), (8, true), (9, true), (4, true), (1, false), (5, false), (6, true), (3, true), (4, false), (6, false), (0, true), (0, true)]) 0 true ptree_86 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_96 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true), (7, true), (4, false), (5, true), (8, false), (5, true), (8, false), (9, false), (9, false), (6, false), (1, true), (8, false), (9, false)]) 22
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true), (7, true), (4, false), (5, true), (8, false), (5, true), (8, false), (9, false), (9, false), (6, false), (1, true), (8, false), (9, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true), (7, true), (4, false), (5, true), (8, false), (5, true), (8, false), (9, false), (9, false), (6, false), (1, true), (8, false), (9, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true), (7, true), (4, false), (5, true), (8, false), (5, true), (8, false), (9, false), (9, false), (6, false), (1, true), (8, false), (9, false)]) pcut_96 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_106 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, true), (9, true), (1, false), (1, false), (5, false), (5, false), (8, true), (4, false), (5, false), (8, true), (8, true), (9, true), (0, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, true), (8, true), (9, true), (7, true), (0, false), (2, false), (7, false), (1, false), (1, false), (3, true)]) 39
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, true), (9, true), (1, false), (1, false), (5, false), (5, false), (8, true), (4, false), (5, false), (8, true), (8, true), (9, true), (0, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, true), (8, true), (9, true), (7, true), (0, false), (2, false), (7, false), (1, false), (1, false), (3, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, true), (9, true), (1, false), (1, false), (5, false), (5, false), (8, true), (4, false), (5, false), (8, true), (8, true), (9, true), (0, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, true), (8, true), (9, true), (7, true), (0, false), (2, false), (7, false), (1, false), (1, false), (3, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, true), (9, true), (1, false), (1, false), (5, false), (5, false), (8, true), (4, false), (5, false), (8, true), (8, true), (9, true), (0, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, true), (8, true), (9, true), (7, true), (0, false), (2, false), (7, false), (1, false), (1, false), (3, true)]) 3 true ptree_106 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_116 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, false), (4, false), (1, true), (5, true), (8, true), (4, true), (9, true)]) 17
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, false), (4, false), (1, true), (5, true), (8, true), (4, true), (9, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, false), (4, false), (1, true), (5, true), (8, true), (4, true), (9, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, false), (4, false), (1, true), (5, true), (8, true), (4, true), (9, true)]) pcut_116 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_126 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, true), (7, false), (0, false), (2, false), (4, true)]) 12
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, true), (7, false), (0, false), (2, false), (4, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, true), (7, false), (0, false), (2, false), (4, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, true), (7, false), (0, false), (2, false), (4, true)]) pcut_126 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9667
