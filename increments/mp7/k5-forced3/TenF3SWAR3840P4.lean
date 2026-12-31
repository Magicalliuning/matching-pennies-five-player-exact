import TenF3SWAR3840Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3840

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_4 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false), (6, true), (8, true), (9, true), (3, true), (1, true), (2, true), (6, true), (8, true), (9, true), (5, true), (4, false), (7, true)]) 19
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false), (6, true), (8, true), (9, true), (3, true), (1, true), (2, true), (6, true), (8, true), (9, true), (5, true), (4, false), (7, true)])
      (walkML (initML H3840) [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false), (6, true), (8, true), (9, true), (3, true), (1, true), (2, true), (6, true), (8, true), (9, true), (5, true), (4, false), (7, true)])
      (walkML (initML T3840) [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false), (6, true), (8, true), (9, true), (3, true), (1, true), (2, true), (6, true), (8, true), (9, true), (5, true), (4, false), (7, true)]) pcut_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_12 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true), (1, true), (9, true)]) 10
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true), (1, true), (9, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true), (1, true), (9, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true), (1, true), (9, true)]) 2 true ptree_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_20 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, false)]) 10
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, false)]) 2 false ptree_20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_28 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, false), (1, true), (0, true)]) 10
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, false), (1, true), (0, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, false), (1, true), (0, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, false), (1, true), (0, true)]) 2 true ptree_28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_36 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false)]) 6
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false)]) 2 false ptree_36 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_44 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false), (5, false), (8, false), (3, false), (6, false), (7, false), (4, true)]) 25
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false), (5, false), (8, false), (3, false), (6, false), (7, false), (4, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false), (5, false), (8, false), (3, false), (6, false), (7, false), (4, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false), (5, false), (8, false), (3, false), (6, false), (7, false), (4, true)]) 5 true ptree_44 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_52 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, false), (2, false)]) 10
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, false), (2, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, false), (2, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, false), (2, false)]) 0 true ptree_52 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_60 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, true), (5, false), (8, false), (6, false), (4, true), (7, true), (8, true), (7, true), (5, false), (4, true), (6, false), (3, true), (1, true), (2, true), (4, true), (5, false), (6, false), (7, true), (7, true), (8, true), (3, false), (0, true), (3, true), (9, true), (1, true), (1, true), (2, true), (2, true), (4, true), (4, true), (5, false)]) 44
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, true), (5, false), (8, false), (6, false), (4, true), (7, true), (8, true), (7, true), (5, false), (4, true), (6, false), (3, true), (1, true), (2, true), (4, true), (5, false), (6, false), (7, true), (7, true), (8, true), (3, false), (0, true), (3, true), (9, true), (1, true), (1, true), (2, true), (2, true), (4, true), (4, true), (5, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, true), (5, false), (8, false), (6, false), (4, true), (7, true), (8, true), (7, true), (5, false), (4, true), (6, false), (3, true), (1, true), (2, true), (4, true), (5, false), (6, false), (7, true), (7, true), (8, true), (3, false), (0, true), (3, true), (9, true), (1, true), (1, true), (2, true), (2, true), (4, true), (4, true), (5, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, true), (5, false), (8, false), (6, false), (4, true), (7, true), (8, true), (7, true), (5, false), (4, true), (6, false), (3, true), (1, true), (2, true), (4, true), (5, false), (6, false), (7, true), (7, true), (8, true), (3, false), (0, true), (3, true), (9, true), (1, true), (1, true), (2, true), (2, true), (4, true), (4, true), (5, false)]) 5 false ptree_60 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_68 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, true), (3, false), (8, true)]) 14
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, true), (3, false), (8, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, true), (3, false), (8, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, true), (3, false), (8, true)]) pcut_68 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_76 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true), (9, true)]) 12
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true), (9, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true), (9, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true), (9, true)]) pcut_76 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_84 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false), (7, false), (5, false), (6, true), (8, true), (4, false), (3, true), (6, true), (8, true), (9, true), (5, true), (4, false), (7, true)]) 21
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false), (7, false), (5, false), (6, true), (8, true), (4, false), (3, true), (6, true), (8, true), (9, true), (5, true), (4, false), (7, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false), (7, false), (5, false), (6, true), (8, true), (4, false), (3, true), (6, true), (8, true), (9, true), (5, true), (4, false), (7, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false), (7, false), (5, false), (6, true), (8, true), (4, false), (3, true), (6, true), (8, true), (9, true), (5, true), (4, false), (7, true)]) pcut_84 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_92 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false)]) 9
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false)]) pcut_92 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_100 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true)]) 6
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true)]) pcut_100 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_108 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, false), (9, true)]) 9
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, false), (9, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, false), (9, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, false), (9, true)]) 1 false ptree_108 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_116 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, false), (2, true), (9, false), (1, true), (2, true)]) 9
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, false), (2, true), (9, false), (1, true), (2, true)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, false), (2, true), (9, false), (1, true), (2, true)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, false), (2, true), (9, false), (1, true), (2, true)]) 0 true ptree_116 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_124 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, false), (2, true), (0, true)]) 10
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, false), (2, true), (0, true)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, false), (2, true), (0, true)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, false), (2, true), (0, true)]) 9 false ptree_124 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_132 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, true)]) 12
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, true)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, true)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, true)]) 3 false ptree_132 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_140 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, false)]) 5
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, false)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, false)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, false)]) pcut_140 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3840
