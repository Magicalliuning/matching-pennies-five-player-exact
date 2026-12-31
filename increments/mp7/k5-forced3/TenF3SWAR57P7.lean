import TenF3SWAR57Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR57

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, false), (7, false), (3, true), (6, true)]) 5
      (walkP (mulMask 10 H57 T57) [(0, false), (1, false), (7, false), (3, true), (6, true)])
      (walkML (initML H57) [(0, false), (1, false), (7, false), (3, true), (6, true)])
      (walkML (initML T57) [(0, false), (1, false), (7, false), (3, true), (6, true)]) 5 true ptree_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_15 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false), (3, true), (5, true), (8, true), (4, true), (6, true), (5, true), (7, true), (8, true), (3, false), (4, false), (1, true), (5, true), (7, true)]) 29
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false), (3, true), (5, true), (8, true), (4, true), (6, true), (5, true), (7, true), (8, true), (3, false), (4, false), (1, true), (5, true), (7, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false), (3, true), (5, true), (8, true), (4, true), (6, true), (5, true), (7, true), (8, true), (3, false), (4, false), (1, true), (5, true), (7, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false), (3, true), (5, true), (8, true), (4, true), (6, true), (5, true), (7, true), (8, true), (3, false), (4, false), (1, true), (5, true), (7, true)]) pcut_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_23 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, false)]) 9
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, false)]) pcut_23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_31 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, true), (2, true), (9, true), (0, false), (1, true), (2, true)]) 9
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, true), (2, true), (9, true), (0, false), (1, true), (2, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, true), (2, true), (9, true), (0, false), (1, true), (2, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, true), (2, true), (9, true), (0, false), (1, true), (2, true)]) 9 true ptree_31 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_39 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true), (6, false), (4, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false)]) 18
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true), (6, false), (4, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true), (6, false), (4, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true), (6, false), (4, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false)]) pcut_39 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_47 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, false), (8, true), (6, true), (5, true), (2, false), (3, true)]) 13
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, false), (8, true), (6, true), (5, true), (2, false), (3, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, false), (8, true), (6, true), (5, true), (2, false), (3, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, false), (8, true), (6, true), (5, true), (2, false), (3, true)]) pcut_47 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_55 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false), (5, true), (8, true), (2, false), (4, false), (6, true), (5, false), (7, false), (9, false), (0, false), (1, true), (3, true), (4, false), (7, false), (8, true), (2, true), (3, true)]) 25
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false), (5, true), (8, true), (2, false), (4, false), (6, true), (5, false), (7, false), (9, false), (0, false), (1, true), (3, true), (4, false), (7, false), (8, true), (2, true), (3, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false), (5, true), (8, true), (2, false), (4, false), (6, true), (5, false), (7, false), (9, false), (0, false), (1, true), (3, true), (4, false), (7, false), (8, true), (2, true), (3, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false), (5, true), (8, true), (2, false), (4, false), (6, true), (5, false), (7, false), (9, false), (0, false), (1, true), (3, true), (4, false), (7, false), (8, true), (2, true), (3, true)]) 5 false ptree_55 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_63 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false), (2, true), (6, true), (1, false), (8, false), (4, false), (5, true), (7, false), (9, true), (6, true), (1, true), (0, false), (3, false), (4, false), (5, true), (7, false), (9, true)]) 32
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false), (2, true), (6, true), (1, false), (8, false), (4, false), (5, true), (7, false), (9, true), (6, true), (1, true), (0, false), (3, false), (4, false), (5, true), (7, false), (9, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false), (2, true), (6, true), (1, false), (8, false), (4, false), (5, true), (7, false), (9, true), (6, true), (1, true), (0, false), (3, false), (4, false), (5, true), (7, false), (9, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false), (2, true), (6, true), (1, false), (8, false), (4, false), (5, true), (7, false), (9, true), (6, true), (1, true), (0, false), (3, false), (4, false), (5, true), (7, false), (9, true)]) 8 false ptree_63 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_71 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false), (5, false), (6, false), (9, false), (0, false), (1, true), (4, false), (7, false), (8, true), (2, true)]) 24
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false), (5, false), (6, false), (9, false), (0, false), (1, true), (4, false), (7, false), (8, true), (2, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false), (5, false), (6, false), (9, false), (0, false), (1, true), (4, false), (7, false), (8, true), (2, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false), (5, false), (6, false), (9, false), (0, false), (1, true), (4, false), (7, false), (8, true), (2, true)]) pcut_71 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_79 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, false), (3, true), (6, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true)]) 22
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, false), (3, true), (6, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, false), (3, true), (6, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, false), (3, true), (6, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true)]) 3 true ptree_79 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_87 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, true), (5, false), (4, false), (9, false), (3, true), (6, false), (5, false), (5, false), (6, false), (6, false), (7, true), (8, true), (8, true), (1, true)]) 24
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, true), (5, false), (4, false), (9, false), (3, true), (6, false), (5, false), (5, false), (6, false), (6, false), (7, true), (8, true), (8, true), (1, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, true), (5, false), (4, false), (9, false), (3, true), (6, false), (5, false), (5, false), (6, false), (6, false), (7, true), (8, true), (8, true), (1, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, true), (5, false), (4, false), (9, false), (3, true), (6, false), (5, false), (5, false), (6, false), (6, false), (7, true), (8, true), (8, true), (1, true)]) pcut_87 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_95 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false), (4, false), (8, false), (9, false), (3, false), (5, true), (6, true), (8, false), (1, true)]) 24
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false), (4, false), (8, false), (9, false), (3, false), (5, true), (6, true), (8, false), (1, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false), (4, false), (8, false), (9, false), (3, false), (5, true), (6, true), (8, false), (1, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false), (4, false), (8, false), (9, false), (3, false), (5, true), (6, true), (8, false), (1, true)]) pcut_95 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_103 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false)]) 12
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false)]) pcut_103 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_111 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false), (1, false)]) 10
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false), (1, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false), (1, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false), (1, false)]) pcut_111 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_119 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false)]) 5
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false)]) pcut_119 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_127 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false)]) 18
      (walkP (mulMask 10 H57 T57) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false)])
      (walkML (initML H57) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false)])
      (walkML (initML T57) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false)]) pcut_127 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR57
