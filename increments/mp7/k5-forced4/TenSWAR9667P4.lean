import TenSWAR9667Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9667

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_4 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, false), (2, false), (1, false), (8, false), (6, true), (7, true), (1, true), (0, true), (3, true), (6, true), (7, true), (4, true), (9, true), (2, true), (8, true)]) 16
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, false), (2, false), (1, false), (8, false), (6, true), (7, true), (1, true), (0, true), (3, true), (6, true), (7, true), (4, true), (9, true), (2, true), (8, true)])
      (walkML (initML H9667) [(0, true), (3, false), (2, false), (1, false), (8, false), (6, true), (7, true), (1, true), (0, true), (3, true), (6, true), (7, true), (4, true), (9, true), (2, true), (8, true)])
      (walkML (initML T9667) [(0, true), (3, false), (2, false), (1, false), (8, false), (6, true), (7, true), (1, true), (0, true), (3, true), (6, true), (7, true), (4, true), (9, true), (2, true), (8, true)]) pcut_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_14 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, false), (0, false)]) 10
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, false), (0, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, false), (0, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, false), (0, false)]) 3 true ptree_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_24 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true)]) 12
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true)]) 1 true ptree_24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_34 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false), (5, true), (3, false), (1, true), (5, false), (2, false), (4, false), (7, false), (0, true), (2, false), (4, false), (6, true), (8, true), (9, true)]) 22
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false), (5, true), (3, false), (1, true), (5, false), (2, false), (4, false), (7, false), (0, true), (2, false), (4, false), (6, true), (8, true), (9, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false), (5, true), (3, false), (1, true), (5, false), (2, false), (4, false), (7, false), (0, true), (2, false), (4, false), (6, true), (8, true), (9, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false), (5, true), (3, false), (1, true), (5, false), (2, false), (4, false), (7, false), (0, true), (2, false), (4, false), (6, true), (8, true), (9, true)]) 3 false ptree_34 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_44 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true)]) 8
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true)]) pcut_44 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_54 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, true), (9, false), (5, true), (3, false), (2, true), (8, false), (4, false), (5, true), (9, false), (6, false), (0, true), (1, true), (8, false), (9, false)]) 22
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, true), (9, false), (5, true), (3, false), (2, true), (8, false), (4, false), (5, true), (9, false), (6, false), (0, true), (1, true), (8, false), (9, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, true), (9, false), (5, true), (3, false), (2, true), (8, false), (4, false), (5, true), (9, false), (6, false), (0, true), (1, true), (8, false), (9, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, true), (9, false), (5, true), (3, false), (2, true), (8, false), (4, false), (5, true), (9, false), (6, false), (0, true), (1, true), (8, false), (9, false)]) 3 false ptree_54 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_64 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, true), (8, false), (9, true), (0, false), (3, false), (9, false), (1, true), (1, true)]) 37
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, true), (8, false), (9, true), (0, false), (3, false), (9, false), (1, true), (1, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, true), (8, false), (9, true), (0, false), (3, false), (9, false), (1, true), (1, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, true), (8, false), (9, true), (0, false), (3, false), (9, false), (1, true), (1, true)]) pcut_64 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_74 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, true), (9, true), (3, false), (5, false), (6, true), (8, true), (9, true), (3, true), (0, true), (1, false), (2, false), (4, false), (6, true), (8, true), (5, true), (0, true), (0, true), (1, false)]) 35
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, true), (9, true), (3, false), (5, false), (6, true), (8, true), (9, true), (3, true), (0, true), (1, false), (2, false), (4, false), (6, true), (8, true), (5, true), (0, true), (0, true), (1, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, true), (9, true), (3, false), (5, false), (6, true), (8, true), (9, true), (3, true), (0, true), (1, false), (2, false), (4, false), (6, true), (8, true), (5, true), (0, true), (0, true), (1, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, true), (9, true), (3, false), (5, false), (6, true), (8, true), (9, true), (3, true), (0, true), (1, false), (2, false), (4, false), (6, true), (8, true), (5, true), (0, true), (0, true), (1, false)]) pcut_74 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_84 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, false)]) 8
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, false)]) pcut_84 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_94 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true), (7, true), (4, false), (5, true), (8, false), (5, true), (8, false), (9, false), (9, false), (6, false), (1, true), (8, false), (9, false), (3, true), (6, true), (0, true), (1, true), (2, false), (5, true), (7, true), (8, false), (9, false), (4, true), (0, true), (0, true), (1, true), (1, true), (2, false), (3, false)]) 38
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true), (7, true), (4, false), (5, true), (8, false), (5, true), (8, false), (9, false), (9, false), (6, false), (1, true), (8, false), (9, false), (3, true), (6, true), (0, true), (1, true), (2, false), (5, true), (7, true), (8, false), (9, false), (4, true), (0, true), (0, true), (1, true), (1, true), (2, false), (3, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true), (7, true), (4, false), (5, true), (8, false), (5, true), (8, false), (9, false), (9, false), (6, false), (1, true), (8, false), (9, false), (3, true), (6, true), (0, true), (1, true), (2, false), (5, true), (7, true), (8, false), (9, false), (4, true), (0, true), (0, true), (1, true), (1, true), (2, false), (3, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true), (7, true), (4, false), (5, true), (8, false), (5, true), (8, false), (9, false), (9, false), (6, false), (1, true), (8, false), (9, false), (3, true), (6, true), (0, true), (1, true), (2, false), (5, true), (7, true), (8, false), (9, false), (4, true), (0, true), (0, true), (1, true), (1, true), (2, false), (3, false)]) 4 false ptree_94 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_104 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, true), (9, true), (1, false), (1, false), (5, false), (5, false), (8, true), (4, false), (5, false), (8, true), (8, true), (9, true), (0, true), (2, false), (1, false), (3, true), (4, false), (5, false), (6, true), (8, true), (9, true), (7, true), (2, true), (0, false)]) 35
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, true), (9, true), (1, false), (1, false), (5, false), (5, false), (8, true), (4, false), (5, false), (8, true), (8, true), (9, true), (0, true), (2, false), (1, false), (3, true), (4, false), (5, false), (6, true), (8, true), (9, true), (7, true), (2, true), (0, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, true), (9, true), (1, false), (1, false), (5, false), (5, false), (8, true), (4, false), (5, false), (8, true), (8, true), (9, true), (0, true), (2, false), (1, false), (3, true), (4, false), (5, false), (6, true), (8, true), (9, true), (7, true), (2, true), (0, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, true), (9, true), (1, false), (1, false), (5, false), (5, false), (8, true), (4, false), (5, false), (8, true), (8, true), (9, true), (0, true), (2, false), (1, false), (3, true), (4, false), (5, false), (6, true), (8, true), (9, true), (7, true), (2, true), (0, false)]) 7 false ptree_104 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_114 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, false), (4, false), (1, true), (5, true), (8, true), (4, true), (9, true), (0, true), (2, true), (3, true), (5, true), (6, true), (8, true), (1, false)]) 24
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, false), (4, false), (1, true), (5, true), (8, true), (4, true), (9, true), (0, true), (2, true), (3, true), (5, true), (6, true), (8, true), (1, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, false), (4, false), (1, true), (5, true), (8, true), (4, true), (9, true), (0, true), (2, true), (3, true), (5, true), (6, true), (8, true), (1, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, false), (4, false), (1, true), (5, true), (8, true), (4, true), (9, true), (0, true), (2, true), (3, true), (5, true), (6, true), (8, true), (1, false)]) 4 false ptree_114 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_124 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, true), (7, false), (0, false), (2, false), (4, false)]) 12
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, true), (7, false), (0, false), (2, false), (4, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, true), (7, false), (0, false), (2, false), (4, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, true), (7, false), (0, false), (2, false), (4, false)]) 5 true ptree_124 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_134 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, false)]) 1
      (walkP (mulMask 10 H9667 T9667) [(0, false)])
      (walkML (initML H9667) [(0, false)])
      (walkML (initML T9667) [(0, false)]) pcut_134 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9667
