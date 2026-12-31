import TenF3SWAR3840Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3840

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_5 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false), (6, true), (8, true), (9, true), (3, true)]) 11
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false), (6, true), (8, true), (9, true), (3, true)])
      (walkML (initML H3840) [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false), (6, true), (8, true), (9, true), (3, true)])
      (walkML (initML T3840) [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false), (6, true), (8, true), (9, true), (3, true)]) pcut_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_13 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true), (1, true)]) 9
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true), (1, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true), (1, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true), (1, true)]) 9 false ptree_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_21 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true), (3, false)]) 13
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true), (3, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true), (3, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true), (3, false)]) 8 false ptree_21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_29 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, false), (1, true), (0, true)]) 10
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, false), (1, true), (0, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, false), (1, true), (0, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, false), (1, true), (0, true)]) pcut_29 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_37 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, false), (1, false), (2, true)]) 11
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, false), (1, false), (2, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, false), (1, false), (2, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, false), (1, false), (2, true)]) 9 false ptree_37 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_45 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false), (5, false), (8, false), (3, false), (6, false), (7, false)]) 24
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false), (5, false), (8, false), (3, false), (6, false), (7, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false), (5, false), (8, false), (3, false), (6, false), (7, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false), (5, false), (8, false), (3, false), (6, false), (7, false)]) 4 false ptree_45 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_53 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, false), (2, true), (0, false)]) 11
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, false), (2, true), (0, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, false), (2, true), (0, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, false), (2, true), (0, false)]) 9 true ptree_53 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_61 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, true), (5, false), (8, false), (6, false), (4, true), (7, true), (8, true), (7, true), (5, false), (4, true), (6, false), (3, true)]) 25
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, true), (5, false), (8, false), (6, false), (4, true), (7, true), (8, true), (7, true), (5, false), (4, true), (6, false), (3, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, true), (5, false), (8, false), (6, false), (4, true), (7, true), (8, true), (7, true), (5, false), (4, true), (6, false), (3, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, true), (5, false), (8, false), (6, false), (4, true), (7, true), (8, true), (7, true), (5, false), (4, true), (6, false), (3, true)]) pcut_61 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_69 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, true)]) 12
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, true)]) pcut_69 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_77 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true)]) 11
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true)]) pcut_77 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_85 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false), (7, false), (5, false), (6, true), (8, true), (4, false), (3, true)]) 15
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false), (7, false), (5, false), (6, true), (8, true), (4, false), (3, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false), (7, false), (5, false), (6, true), (8, true), (4, false), (3, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false), (7, false), (5, false), (6, true), (8, true), (4, false), (3, true)]) pcut_85 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_93 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false)]) 7
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false)]) pcut_93 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_101 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (1, false), (2, true), (0, false)]) 8
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, false), (2, true), (0, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, false), (2, true), (0, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, false), (2, true), (0, false)]) 2 true ptree_101 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_109 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, false), (9, true)]) 9
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, false), (9, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, false), (9, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, false), (9, true)]) pcut_109 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_117 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, false), (2, true), (9, false), (1, true)]) 8
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, false), (2, true), (9, false), (1, true)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, false), (2, true), (9, false), (1, true)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, false), (2, true), (9, false), (1, true)]) pcut_117 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_125 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, false), (2, true)]) 9
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, false), (2, true)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, false), (2, true)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, false), (2, true)]) pcut_125 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_133 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, true)]) 11
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, true)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, true)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, true)]) 9 false ptree_133 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_141 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, true), (1, true), (2, true), (0, false)]) 7
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, true), (1, true), (2, true), (0, false)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, true), (1, true), (2, true), (0, false)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, true), (1, true), (2, true), (0, false)]) 9 false ptree_141 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3840
