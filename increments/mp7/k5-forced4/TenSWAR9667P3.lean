import TenSWAR9667Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9667

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_3 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, false), (2, false), (1, false), (8, false), (6, true), (7, true), (1, true), (0, true), (3, true), (6, true), (7, true), (4, true), (9, true), (2, true), (8, true), (0, true), (4, true), (5, true), (6, true), (7, true), (9, true)]) 22
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, false), (2, false), (1, false), (8, false), (6, true), (7, true), (1, true), (0, true), (3, true), (6, true), (7, true), (4, true), (9, true), (2, true), (8, true), (0, true), (4, true), (5, true), (6, true), (7, true), (9, true)])
      (walkML (initML H9667) [(0, true), (3, false), (2, false), (1, false), (8, false), (6, true), (7, true), (1, true), (0, true), (3, true), (6, true), (7, true), (4, true), (9, true), (2, true), (8, true), (0, true), (4, true), (5, true), (6, true), (7, true), (9, true)])
      (walkML (initML T9667) [(0, true), (3, false), (2, false), (1, false), (8, false), (6, true), (7, true), (1, true), (0, true), (3, true), (6, true), (7, true), (4, true), (9, true), (2, true), (8, true), (0, true), (4, true), (5, true), (6, true), (7, true), (9, true)]) 1 false ptree_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_13 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, false)]) 7
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, false)]) 2 false ptree_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_23 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true), (9, false)]) 15
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true), (9, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true), (9, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true), (9, false)]) pcut_23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_33 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false), (5, true), (3, false), (1, true), (5, false), (2, false), (4, false), (7, false), (0, true), (2, false), (4, false), (6, true), (8, true), (9, true), (3, true), (8, true)]) 24
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false), (5, true), (3, false), (1, true), (5, false), (2, false), (4, false), (7, false), (0, true), (2, false), (4, false), (6, true), (8, true), (9, true), (3, true), (8, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false), (5, true), (3, false), (1, true), (5, false), (2, false), (4, false), (7, false), (0, true), (2, false), (4, false), (6, true), (8, true), (9, true), (3, true), (8, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false), (5, true), (3, false), (1, true), (5, false), (2, false), (4, false), (7, false), (0, true), (2, false), (4, false), (6, true), (8, true), (9, true), (3, true), (8, true)]) 5 false ptree_33 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_43 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, true)]) 9
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, true)]) pcut_43 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_53 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, true), (9, false), (5, true), (3, false), (2, true), (8, false), (4, false), (5, true), (9, false), (6, false), (0, true), (1, true), (8, false), (9, false), (3, true), (6, true), (0, true), (1, true), (2, true), (5, true), (7, true), (8, false), (9, false)]) 31
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, true), (9, false), (5, true), (3, false), (2, true), (8, false), (4, false), (5, true), (9, false), (6, false), (0, true), (1, true), (8, false), (9, false), (3, true), (6, true), (0, true), (1, true), (2, true), (5, true), (7, true), (8, false), (9, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, true), (9, false), (5, true), (3, false), (2, true), (8, false), (4, false), (5, true), (9, false), (6, false), (0, true), (1, true), (8, false), (9, false), (3, true), (6, true), (0, true), (1, true), (2, true), (5, true), (7, true), (8, false), (9, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, true), (9, false), (5, true), (3, false), (2, true), (8, false), (4, false), (5, true), (9, false), (6, false), (0, true), (1, true), (8, false), (9, false), (3, true), (6, true), (0, true), (1, true), (2, true), (5, true), (7, true), (8, false), (9, false)]) 4 true ptree_53 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_63 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, true), (8, false), (9, true), (0, false), (3, false), (9, false), (1, true), (1, true), (1, true), (2, false), (2, false), (4, false), (4, false), (5, true), (5, true), (5, true), (6, true), (6, true), (6, true), (7, true), (7, true), (7, true), (8, false), (2, false), (4, false)]) 54
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, true), (8, false), (9, true), (0, false), (3, false), (9, false), (1, true), (1, true), (1, true), (2, false), (2, false), (4, false), (4, false), (5, true), (5, true), (5, true), (6, true), (6, true), (6, true), (7, true), (7, true), (7, true), (8, false), (2, false), (4, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, true), (8, false), (9, true), (0, false), (3, false), (9, false), (1, true), (1, true), (1, true), (2, false), (2, false), (4, false), (4, false), (5, true), (5, true), (5, true), (6, true), (6, true), (6, true), (7, true), (7, true), (7, true), (8, false), (2, false), (4, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, true), (8, false), (9, true), (0, false), (3, false), (9, false), (1, true), (1, true), (1, true), (2, false), (2, false), (4, false), (4, false), (5, true), (5, true), (5, true), (6, true), (6, true), (6, true), (7, true), (7, true), (7, true), (8, false), (2, false), (4, false)]) 0 false ptree_63 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_73 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, true), (9, true), (3, false), (5, false), (6, true), (8, true), (9, true), (3, true), (0, true), (1, false), (2, false), (4, false), (6, true), (8, true), (5, true), (0, true), (0, true), (1, false), (2, false), (2, false), (3, false), (5, false), (7, false), (0, true), (4, false), (4, false), (6, true), (6, true), (6, true), (8, true), (8, true), (8, true), (9, true), (2, false), (4, false), (9, true), (9, true)]) 54
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, true), (9, true), (3, false), (5, false), (6, true), (8, true), (9, true), (3, true), (0, true), (1, false), (2, false), (4, false), (6, true), (8, true), (5, true), (0, true), (0, true), (1, false), (2, false), (2, false), (3, false), (5, false), (7, false), (0, true), (4, false), (4, false), (6, true), (6, true), (6, true), (8, true), (8, true), (8, true), (9, true), (2, false), (4, false), (9, true), (9, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, true), (9, true), (3, false), (5, false), (6, true), (8, true), (9, true), (3, true), (0, true), (1, false), (2, false), (4, false), (6, true), (8, true), (5, true), (0, true), (0, true), (1, false), (2, false), (2, false), (3, false), (5, false), (7, false), (0, true), (4, false), (4, false), (6, true), (6, true), (6, true), (8, true), (8, true), (8, true), (9, true), (2, false), (4, false), (9, true), (9, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, true), (9, true), (3, false), (5, false), (6, true), (8, true), (9, true), (3, true), (0, true), (1, false), (2, false), (4, false), (6, true), (8, true), (5, true), (0, true), (0, true), (1, false), (2, false), (2, false), (3, false), (5, false), (7, false), (0, true), (4, false), (4, false), (6, true), (6, true), (6, true), (8, true), (8, true), (8, true), (9, true), (2, false), (4, false), (9, true), (9, true)]) 3 false ptree_73 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_83 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true)]) 8
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true)]) 9 false ptree_83 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_93 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true), (7, true), (4, false), (5, true), (8, false), (5, true), (8, false), (9, false), (9, false), (6, false), (1, true), (8, false), (9, false), (3, false), (0, true), (1, true), (2, false), (5, true), (7, true), (4, true), (8, false), (9, false), (6, true), (3, true), (4, false), (6, false), (0, true)]) 36
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true), (7, true), (4, false), (5, true), (8, false), (5, true), (8, false), (9, false), (9, false), (6, false), (1, true), (8, false), (9, false), (3, false), (0, true), (1, true), (2, false), (5, true), (7, true), (4, true), (8, false), (9, false), (6, true), (3, true), (4, false), (6, false), (0, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true), (7, true), (4, false), (5, true), (8, false), (5, true), (8, false), (9, false), (9, false), (6, false), (1, true), (8, false), (9, false), (3, false), (0, true), (1, true), (2, false), (5, true), (7, true), (4, true), (8, false), (9, false), (6, true), (3, true), (4, false), (6, false), (0, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true), (7, true), (4, false), (5, true), (8, false), (5, true), (8, false), (9, false), (9, false), (6, false), (1, true), (8, false), (9, false), (3, false), (0, true), (1, true), (2, false), (5, true), (7, true), (4, true), (8, false), (9, false), (6, true), (3, true), (4, false), (6, false), (0, true)]) 0 true ptree_93 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_103 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, false), (9, true)]) 13
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, false), (9, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, false), (9, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, false), (9, true)]) pcut_103 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_113 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, true), (8, false), (9, false), (5, true), (1, true), (4, false), (5, true), (5, true), (8, false)]) 20
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, true), (8, false), (9, false), (5, true), (1, true), (4, false), (5, true), (5, true), (8, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, true), (8, false), (9, false), (5, true), (1, true), (4, false), (5, true), (5, true), (8, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, true), (8, false), (9, false), (5, true), (1, true), (4, false), (5, true), (5, true), (8, false)]) pcut_113 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_123 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false)]) 9
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false)]) pcut_123 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_133 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, false)]) 2
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, false)])
      (walkML (initML H9667) [(0, true), (3, false)])
      (walkML (initML T9667) [(0, true), (3, false)]) pcut_133 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9667
