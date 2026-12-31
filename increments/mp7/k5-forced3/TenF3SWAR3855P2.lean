import TenF3SWAR3855Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3855

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_2 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true)]) 11
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true)]) 2 true ptree_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_6 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, false), (3, true), (2, true), (2, true)]) 11
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, false), (3, true), (2, true), (2, true)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, false), (3, true), (2, true), (2, true)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, false), (3, true), (2, true), (2, true)]) 2 true ptree_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_10 :
    checkCutNonHoles allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true), (4, false), (6, true), (8, false), (5, false)]) 16
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true), (4, false), (6, true), (8, false), (5, false)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true), (4, false), (6, true), (8, false), (5, false)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true), (4, false), (6, true), (8, false), (5, false)]) pcut_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_14 :
    checkCutNonHoles allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true)]) 10
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true)]) pcut_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_18 :
    checkCutNonHoles allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true)]) 3
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true)]) pcut_18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_22 :
    checkCutNonHoles allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true)]) 6
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true)])
      (walkML (initML H3855) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true)])
      (walkML (initML T3855) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true)]) pcut_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_26 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, false), (3, true), (7, true), (0, true)]) 5
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, false), (3, true), (7, true), (0, true)])
      (walkML (initML H3855) [(0, true), (1, false), (3, true), (7, true), (0, true)])
      (walkML (initML T3855) [(0, true), (1, false), (3, true), (7, true), (0, true)]) 3 true ptree_26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_30 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, false), (7, false)]) 6
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, false), (7, false)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, false), (7, false)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, false), (7, false)]) 2 true ptree_30 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_34 :
    checkCutNonHoles allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (1, true), (2, true), (3, true), (7, true), (9, true), (5, true)]) 15
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (1, true), (2, true), (3, true), (7, true), (9, true), (5, true)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (1, true), (2, true), (3, true), (7, true), (9, true), (5, true)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (1, true), (2, true), (3, true), (7, true), (9, true), (5, true)]) pcut_34 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_38 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true), (6, false), (7, false), (2, true), (2, true), (2, true), (3, true), (4, false), (4, false), (5, true), (7, false), (7, false), (8, true), (9, true)]) 24
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true), (6, false), (7, false), (2, true), (2, true), (2, true), (3, true), (4, false), (4, false), (5, true), (7, false), (7, false), (8, true), (9, true)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true), (6, false), (7, false), (2, true), (2, true), (2, true), (3, true), (4, false), (4, false), (5, true), (7, false), (7, false), (8, true), (9, true)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true), (6, false), (7, false), (2, true), (2, true), (2, true), (3, true), (4, false), (4, false), (5, true), (7, false), (7, false), (8, true), (9, true)]) 0 false ptree_38 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_42 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, false), (3, true), (8, true), (1, true), (2, true), (4, false), (5, false), (7, false), (9, true)]) 33
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, false), (3, true), (8, true), (1, true), (2, true), (4, false), (5, false), (7, false), (9, true)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, false), (3, true), (8, true), (1, true), (2, true), (4, false), (5, false), (7, false), (9, true)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, false), (3, true), (8, true), (1, true), (2, true), (4, false), (5, false), (7, false), (9, true)]) 6 true ptree_42 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_46 :
    checkCutNonHoles allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false)]) 12
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false)]) pcut_46 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_50 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true)]) 6
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true)]) 9 false ptree_50 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_54 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true), (0, true), (1, false), (3, false), (1, false), (3, false), (0, true)]) 12
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true), (0, true), (1, false), (3, false), (1, false), (3, false), (0, true)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true), (0, true), (1, false), (3, false), (1, false), (3, false), (0, true)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true), (0, true), (1, false), (3, false), (1, false), (3, false), (0, true)]) 2 true ptree_54 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_58 :
    checkCutNonHoles allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, true), (6, false)]) 5
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, true), (6, false)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, true), (6, false)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, true), (6, false)]) pcut_58 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3855
