import TenF3SWAR3840Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3840

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_6 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false)]) 7
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false)])
      (walkML (initML H3840) [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false)])
      (walkML (initML T3840) [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false)]) pcut_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_14 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true)]) 8
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true)]) pcut_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_22 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, true), (2, true)]) 11
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, true), (2, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, true), (2, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, true), (2, true)]) 0 false ptree_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_30 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, true), (1, false), (2, true)]) 10
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, true), (1, false), (2, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, true), (1, false), (2, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, true), (1, false), (2, true)]) 0 false ptree_30 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_38 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, false), (1, false)]) 10
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, false), (1, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, false), (1, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, false), (1, false)]) 2 false ptree_38 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_46 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false), (5, false)]) 20
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false), (5, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false), (5, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false), (5, false)]) pcut_46 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_54 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, false), (2, true), (0, true)]) 11
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, false), (2, true), (0, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, false), (2, true), (0, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, false), (2, true), (0, true)]) 9 false ptree_54 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_62 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, true), (5, false), (8, true), (6, false), (4, true), (4, true), (5, false), (3, true), (5, false), (6, false), (6, false), (7, true), (1, true), (2, true), (4, true), (7, true)]) 29
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, true), (5, false), (8, true), (6, false), (4, true), (4, true), (5, false), (3, true), (5, false), (6, false), (6, false), (7, true), (1, true), (2, true), (4, true), (7, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, true), (5, false), (8, true), (6, false), (4, true), (4, true), (5, false), (3, true), (5, false), (6, false), (6, false), (7, true), (1, true), (2, true), (4, true), (7, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, true), (5, false), (8, true), (6, false), (4, true), (4, true), (5, false), (3, true), (5, false), (6, false), (6, false), (7, true), (1, true), (2, true), (4, true), (7, true)]) 7 true ptree_62 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_70 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true), (9, false), (3, false), (4, false), (8, false), (5, true), (7, false), (5, true), (6, true), (8, true), (6, true), (7, false), (4, false), (3, true), (1, true), (2, true), (4, false), (5, true), (5, true), (6, true), (6, true)]) 31
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true), (9, false), (3, false), (4, false), (8, false), (5, true), (7, false), (5, true), (6, true), (8, true), (6, true), (7, false), (4, false), (3, true), (1, true), (2, true), (4, false), (5, true), (5, true), (6, true), (6, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true), (9, false), (3, false), (4, false), (8, false), (5, true), (7, false), (5, true), (6, true), (8, true), (6, true), (7, false), (4, false), (3, true), (1, true), (2, true), (4, false), (5, true), (5, true), (6, true), (6, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true), (9, false), (3, false), (4, false), (8, false), (5, true), (7, false), (5, true), (6, true), (8, true), (6, true), (7, false), (4, false), (3, true), (1, true), (2, true), (4, false), (5, true), (5, true), (6, true), (6, true)]) 7 false ptree_70 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_78 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, false)]) 9
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, false)]) pcut_78 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_86 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false), (7, false)]) 10
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false), (7, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false), (7, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false), (7, false)]) pcut_86 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_94 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true)]) 8
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true)]) 3 false ptree_94 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_102 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (1, false), (2, true), (0, true)]) 8
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, false), (2, true), (0, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, false), (2, true), (0, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, false), (2, true), (0, true)]) 2 true ptree_102 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_110 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true)]) 7
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true)]) 9 true ptree_110 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_118 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, false), (2, true), (9, false)]) 7
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, false), (2, true), (9, false)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, false), (2, true), (9, false)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, false), (2, true), (9, false)]) pcut_118 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_126 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false), (5, false), (8, false), (3, false), (6, false), (7, false), (4, false), (3, false), (6, false)]) 27
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false), (5, false), (8, false), (3, false), (6, false), (7, false), (4, false), (3, false), (6, false)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false), (5, false), (8, false), (3, false), (6, false), (7, false), (4, false), (3, false), (6, false)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false), (5, false), (8, false), (3, false), (6, false), (7, false), (4, false), (3, false), (6, false)]) 5 true ptree_126 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_134 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false)]) 11
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false)]) pcut_134 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_142 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false)]) 1
      (walkP (mulMask 10 H3840 T3840) [(0, false)])
      (walkML (initML H3840) [(0, false)])
      (walkML (initML T3840) [(0, false)]) pcut_142 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3840
