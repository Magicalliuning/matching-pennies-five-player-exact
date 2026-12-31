import TenF3SWAR57Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR57

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_1 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (5, false), (0, false)]) 24
      (walkP (mulMask 10 H57 T57) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (5, false), (0, false)])
      (walkML (initML H57) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (5, false), (0, false)])
      (walkML (initML T57) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (5, false), (0, false)]) pcut_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, false), (2, false), (2, true), (9, true), (1, true)]) 8
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, false), (2, false), (2, true), (9, true), (1, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, false), (2, false), (2, true), (9, true), (1, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, false), (2, false), (2, true), (9, true), (1, true)]) 9 true ptree_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_17 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false), (3, true), (5, true), (8, true), (4, true), (6, true), (5, true), (7, true), (8, true)]) 24
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false), (3, true), (5, true), (8, true), (4, true), (6, true), (5, true), (7, true), (8, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false), (3, true), (5, true), (8, true), (4, true), (6, true), (5, true), (7, true), (8, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false), (3, true), (5, true), (8, true), (4, true), (6, true), (5, true), (7, true), (8, true)]) pcut_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_25 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, true), (1, true), (2, false), (9, true)]) 10
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, true), (1, true), (2, false), (9, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, true), (1, true), (2, false), (9, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, true), (1, true), (2, false), (9, true)]) 1 true ptree_25 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_33 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, true), (2, true), (9, true)]) 6
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, true), (2, true), (9, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, true), (2, true), (9, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, true), (2, true), (9, true)]) 0 true ptree_33 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_41 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true), (6, false)]) 8
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true), (6, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true), (6, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true), (6, false)]) pcut_41 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_49 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, true), (6, false), (3, true), (1, true), (2, false), (5, true), (8, true), (9, true), (4, true), (6, true), (1, true), (5, true), (7, true), (8, true), (9, true)]) 22
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, true), (6, false), (3, true), (1, true), (2, false), (5, true), (8, true), (9, true), (4, true), (6, true), (1, true), (5, true), (7, true), (8, true), (9, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, true), (6, false), (3, true), (1, true), (2, false), (5, true), (8, true), (9, true), (4, true), (6, true), (1, true), (5, true), (7, true), (8, true), (9, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, true), (6, false), (3, true), (1, true), (2, false), (5, true), (8, true), (9, true), (4, true), (6, true), (1, true), (5, true), (7, true), (8, true), (9, true)]) 3 true ptree_49 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_57 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false), (5, true), (8, true), (2, false), (4, false), (6, true), (5, false), (7, false), (9, false)]) 17
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false), (5, true), (8, true), (2, false), (4, false), (6, true), (5, false), (7, false), (9, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false), (5, true), (8, true), (2, false), (4, false), (6, true), (5, false), (7, false), (9, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false), (5, true), (8, true), (2, false), (4, false), (6, true), (5, false), (7, false), (9, false)]) pcut_57 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_65 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false), (2, false)]) 17
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false), (2, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false), (2, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false), (2, false)]) pcut_65 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_73 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true)]) 12
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true)]) 2 true ptree_73 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_81 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, false), (3, true)]) 13
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, false), (3, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, false), (3, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, false), (3, true)]) pcut_81 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_89 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, true), (5, false)]) 12
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, true), (5, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, true), (5, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, true), (5, false)]) 4 true ptree_89 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_97 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, true), (5, false), (5, false), (6, false), (8, true), (4, false), (6, false), (8, true), (9, false), (3, true), (5, false), (6, false), (1, false), (2, true), (3, true), (7, false), (8, true), (4, true), (0, false), (5, false), (6, false)]) 32
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, true), (5, false), (5, false), (6, false), (8, true), (4, false), (6, false), (8, true), (9, false), (3, true), (5, false), (6, false), (1, false), (2, true), (3, true), (7, false), (8, true), (4, true), (0, false), (5, false), (6, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, true), (5, false), (5, false), (6, false), (8, true), (4, false), (6, false), (8, true), (9, false), (3, true), (5, false), (6, false), (1, false), (2, true), (3, true), (7, false), (8, true), (4, true), (0, false), (5, false), (6, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, true), (5, false), (5, false), (6, false), (8, true), (4, false), (6, false), (8, true), (9, false), (3, true), (5, false), (6, false), (1, false), (2, true), (3, true), (7, false), (8, true), (4, true), (0, false), (5, false), (6, false)]) 9 true ptree_97 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_105 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false)]) 8
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false)]) 2 false ptree_105 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_113 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false)]) 8
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false)]) pcut_113 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_121 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true)]) 3
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true)]) pcut_121 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_129 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, true)]) 1
      (walkP (mulMask 10 H57 T57) [(0, true)])
      (walkML (initML H57) [(0, true)])
      (walkML (initML T57) [(0, true)]) pcut_129 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR57
