import TenF3SWAR57Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR57

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_4 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true)]) 8
      (walkP (mulMask 10 H57 T57) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true)])
      (walkML (initML H57) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true)])
      (walkML (initML T57) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true)]) pcut_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_12 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, false)]) 11
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, false)]) 4 false ptree_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_20 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true)]) 12
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true)]) 3 true ptree_20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_28 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, true), (1, true), (2, true)]) 9
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, true), (1, true), (2, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, true), (1, true), (2, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, true), (1, true), (2, true)]) pcut_28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_36 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (7, false), (8, false), (1, true), (2, true)]) 8
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, false), (1, true), (2, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, false), (1, true), (2, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, false), (1, true), (2, true)]) pcut_36 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_44 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, false), (8, true), (6, true), (5, true), (2, false), (3, true), (1, false), (4, false), (7, false), (8, false), (0, false), (4, false), (5, true), (6, true), (7, false), (9, true), (1, true), (5, true), (2, true), (0, false), (3, true)]) 28
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, false), (8, true), (6, true), (5, true), (2, false), (3, true), (1, false), (4, false), (7, false), (8, false), (0, false), (4, false), (5, true), (6, true), (7, false), (9, true), (1, true), (5, true), (2, true), (0, false), (3, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, false), (8, true), (6, true), (5, true), (2, false), (3, true), (1, false), (4, false), (7, false), (8, false), (0, false), (4, false), (5, true), (6, true), (7, false), (9, true), (1, true), (5, true), (2, true), (0, false), (3, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, false), (8, true), (6, true), (5, true), (2, false), (3, true), (1, false), (4, false), (7, false), (8, false), (0, false), (4, false), (5, true), (6, true), (7, false), (9, true), (1, true), (5, true), (2, true), (0, false), (3, true)]) 4 false ptree_44 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_52 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, true)]) 8
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, true)]) 6 true ptree_52 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_60 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false), (2, false), (6, true), (1, false), (8, false), (4, false), (5, true), (5, true), (6, true), (7, false), (9, true), (9, true), (1, true), (0, false), (3, false), (4, false), (7, false)]) 32
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false), (2, false), (6, true), (1, false), (8, false), (4, false), (5, true), (5, true), (6, true), (7, false), (9, true), (9, true), (1, true), (0, false), (3, false), (4, false), (7, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false), (2, false), (6, true), (1, false), (8, false), (4, false), (5, true), (5, true), (6, true), (7, false), (9, true), (9, true), (1, true), (0, false), (3, false), (4, false), (7, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false), (2, false), (6, true), (1, false), (8, false), (4, false), (5, true), (5, true), (6, true), (7, false), (9, true), (9, true), (1, true), (0, false), (3, false), (4, false), (7, false)]) 8 true ptree_60 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_68 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false), (5, false), (6, false), (9, false), (0, false), (1, true), (4, false), (7, false), (8, true), (2, true), (3, true), (5, false), (0, false), (1, true), (4, false), (6, false), (7, false), (8, true)]) 32
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false), (5, false), (6, false), (9, false), (0, false), (1, true), (4, false), (7, false), (8, true), (2, true), (3, true), (5, false), (0, false), (1, true), (4, false), (6, false), (7, false), (8, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false), (5, false), (6, false), (9, false), (0, false), (1, true), (4, false), (7, false), (8, true), (2, true), (3, true), (5, false), (0, false), (1, true), (4, false), (6, false), (7, false), (8, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false), (5, false), (6, false), (9, false), (0, false), (1, true), (4, false), (7, false), (8, true), (2, true), (3, true), (5, false), (0, false), (1, true), (4, false), (6, false), (7, false), (8, true)]) 9 true ptree_68 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_76 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false)]) 9
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false)]) pcut_76 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_84 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, true), (6, true), (4, false), (9, false)]) 15
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, true), (6, true), (4, false), (9, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, true), (6, true), (4, false), (9, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, true), (6, true), (4, false), (9, false)]) pcut_84 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_92 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false), (4, false), (8, false), (9, false), (3, false), (5, true), (6, true), (8, false), (1, true), (5, true), (4, false), (0, false), (2, true), (3, false), (6, true), (7, false), (8, false)]) 32
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false), (4, false), (8, false), (9, false), (3, false), (5, true), (6, true), (8, false), (1, true), (5, true), (4, false), (0, false), (2, true), (3, false), (6, true), (7, false), (8, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false), (4, false), (8, false), (9, false), (3, false), (5, true), (6, true), (8, false), (1, true), (5, true), (4, false), (0, false), (2, true), (3, false), (6, true), (7, false), (8, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false), (4, false), (8, false), (9, false), (3, false), (5, true), (6, true), (8, false), (1, true), (5, true), (4, false), (0, false), (2, true), (3, false), (6, true), (7, false), (8, false)]) 9 true ptree_92 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_100 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, true), (5, false), (5, false), (6, false), (8, true), (4, false), (6, false), (8, true), (9, false), (3, true), (5, false), (6, false), (1, true), (3, true), (4, true), (0, false), (2, true), (5, false), (6, false), (7, false), (8, true)]) 32
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, true), (5, false), (5, false), (6, false), (8, true), (4, false), (6, false), (8, true), (9, false), (3, true), (5, false), (6, false), (1, true), (3, true), (4, true), (0, false), (2, true), (5, false), (6, false), (7, false), (8, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, true), (5, false), (5, false), (6, false), (8, true), (4, false), (6, false), (8, true), (9, false), (3, true), (5, false), (6, false), (1, true), (3, true), (4, true), (0, false), (2, true), (5, false), (6, false), (7, false), (8, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, true), (5, false), (5, false), (6, false), (8, true), (4, false), (6, false), (8, true), (9, false), (3, true), (5, false), (6, false), (1, true), (3, true), (4, true), (0, false), (2, true), (5, false), (6, false), (7, false), (8, true)]) 9 false ptree_100 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_108 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false), (1, false), (3, true)]) 11
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false), (1, false), (3, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false), (1, false), (3, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false), (1, false), (3, true)]) pcut_108 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_116 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, true)]) 7
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, true)]) pcut_116 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_124 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, false), (0, false), (1, true), (3, true), (6, false)]) 30
      (walkP (mulMask 10 H57 T57) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, false), (0, false), (1, true), (3, true), (6, false)])
      (walkML (initML H57) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, false), (0, false), (1, true), (3, true), (6, false)])
      (walkML (initML T57) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, false), (0, false), (1, true), (3, true), (6, false)]) 7 false ptree_124 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR57
