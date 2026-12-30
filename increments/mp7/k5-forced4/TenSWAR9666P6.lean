import TenSWAR9666Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9666

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_6 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (3, false)]) 10
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (3, false)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (3, false)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (3, false)]) 6 true ptree_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_14 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true), (3, true), (6, true), (7, true)]) 12
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true), (3, true), (6, true), (7, true)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true), (3, true), (6, true), (7, true)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true), (3, true), (6, true), (7, true)]) 1 false ptree_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_22 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false), (4, true), (2, true), (9, true), (5, true), (8, true), (1, true), (2, true), (9, true)]) 24
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false), (4, true), (2, true), (9, true), (5, true), (8, true), (1, true), (2, true), (9, true)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false), (4, true), (2, true), (9, true), (5, true), (8, true), (1, true), (2, true), (9, true)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false), (4, true), (2, true), (9, true), (5, true), (8, true), (1, true), (2, true), (9, true)]) 4 false ptree_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_30 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, false), (0, true), (3, true), (6, true), (7, true)]) 12
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, false), (0, true), (3, true), (6, true), (7, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, false), (0, true), (3, true), (6, true), (7, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, false), (0, true), (3, true), (6, true), (7, true)]) 1 true ptree_30 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_38 :
    checkCutNonHoles allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, false)]) 9
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, false)]) pcut_38 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_46 :
    checkCutNonHoles allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, false), (7, true)]) 12
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, false), (7, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, false), (7, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, false), (7, true)]) pcut_46 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_54 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, false), (7, false)]) 12
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, false), (7, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, false), (7, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, false), (7, false)]) 1 true ptree_54 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_62 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, true), (2, false), (9, true), (1, true), (9, false), (1, true), (2, false), (2, false), (2, false), (4, false), (4, false), (4, false), (5, true), (5, true), (8, true), (8, true)]) 31
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, true), (2, false), (9, true), (1, true), (9, false), (1, true), (2, false), (2, false), (2, false), (4, false), (4, false), (4, false), (5, true), (5, true), (8, true), (8, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, true), (2, false), (9, true), (1, true), (9, false), (1, true), (2, false), (2, false), (2, false), (4, false), (4, false), (4, false), (5, true), (5, true), (8, true), (8, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, true), (2, false), (9, true), (1, true), (9, false), (1, true), (2, false), (2, false), (2, false), (4, false), (4, false), (4, false), (5, true), (5, true), (8, true), (8, true)]) 9 true ptree_62 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_70 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, false)]) 12
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, false)]) 1 true ptree_70 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_78 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false), (4, true), (2, true), (9, true), (5, true), (8, true), (1, true), (2, true), (9, true)]) 24
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false), (4, true), (2, true), (9, true), (5, true), (8, true), (1, true), (2, true), (9, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false), (4, true), (2, true), (9, true), (5, true), (8, true), (1, true), (2, true), (9, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false), (4, true), (2, true), (9, true), (5, true), (8, true), (1, true), (2, true), (9, true)]) 4 true ptree_78 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_86 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true), (3, false), (6, false), (7, true), (1, true)]) 13
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true), (3, false), (6, false), (7, true), (1, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true), (3, false), (6, false), (7, true), (1, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true), (3, false), (6, false), (7, true), (1, true)]) 4 false ptree_86 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_94 :
    checkCutNonHoles allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true)]) 6
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true)]) pcut_94 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_102 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true)]) 12
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true)]) 1 true ptree_102 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9666
