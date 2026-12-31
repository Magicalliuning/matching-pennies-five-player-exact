import TenF3SWAR3760Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3760

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_2 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, false), (3, false), (6, false), (4, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, false), (1, true), (2, true), (7, true), (8, true), (9, true), (4, true), (1, true), (5, false), (7, true), (8, true), (9, true), (3, false), (4, true), (0, false), (1, true), (2, true), (5, false)]) 30
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, false), (3, false), (6, false), (4, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, false), (1, true), (2, true), (7, true), (8, true), (9, true), (4, true), (1, true), (5, false), (7, true), (8, true), (9, true), (3, false), (4, true), (0, false), (1, true), (2, true), (5, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, false), (3, false), (6, false), (4, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, false), (1, true), (2, true), (7, true), (8, true), (9, true), (4, true), (1, true), (5, false), (7, true), (8, true), (9, true), (3, false), (4, true), (0, false), (1, true), (2, true), (5, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, false), (3, false), (6, false), (4, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, false), (1, true), (2, true), (7, true), (8, true), (9, true), (4, true), (1, true), (5, false), (7, true), (8, true), (9, true), (3, false), (4, true), (0, false), (1, true), (2, true), (5, false)]) 7 true ptree_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_6 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true), (1, true), (9, true)]) 10
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true), (1, true), (9, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true), (1, true), (9, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true), (1, true), (9, true)]) 2 false ptree_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, false), (2, true)]) 9
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, false), (2, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, false), (2, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, false), (2, true)]) 9 false ptree_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_14 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true)]) 12
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true)]) 4 true ptree_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_18 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false)]) 9
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false)]) pcut_18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_22 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (4, false), (1, true)]) 7
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, false), (1, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, false), (1, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, false), (1, true)]) 2 false ptree_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_26 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false)]) 14
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false)]) pcut_26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_30 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (4, false)]) 6
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, false)]) pcut_30 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_34 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, false), (2, true), (9, false)]) 10
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, false), (2, true), (9, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, false), (2, true), (9, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, false), (2, true), (9, false)]) 2 false ptree_34 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_38 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, false), (3, false), (6, false), (4, false), (7, true), (8, true), (5, false), (3, true), (6, true), (7, true), (8, true), (9, true), (4, true)]) 21
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, false), (3, false), (6, false), (4, false), (7, true), (8, true), (5, false), (3, true), (6, true), (7, true), (8, true), (9, true), (4, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, false), (3, false), (6, false), (4, false), (7, true), (8, true), (5, false), (3, true), (6, true), (7, true), (8, true), (9, true), (4, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, false), (3, false), (6, false), (4, false), (7, true), (8, true), (5, false), (3, true), (6, true), (7, true), (8, true), (9, true), (4, true)]) pcut_38 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_42 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, false)]) 9
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, false)]) pcut_42 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_46 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (1, false), (2, true)]) 9
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (1, false), (2, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (1, false), (2, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (1, false), (2, true)]) 9 false ptree_46 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_50 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (1, false)]) 8
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (1, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (1, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (1, false)]) pcut_50 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_54 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true)]) 5
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, true)]) 1 false ptree_54 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_58 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (6, false), (3, false), (7, false), (9, false), (4, false), (1, true), (2, true), (6, false), (3, false), (5, true), (0, false), (7, false)]) 29
      (walkP (mulMask 10 H3760 T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (6, false), (3, false), (7, false), (9, false), (4, false), (1, true), (2, true), (6, false), (3, false), (5, true), (0, false), (7, false)])
      (walkML (initML H3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (6, false), (3, false), (7, false), (9, false), (4, false), (1, true), (2, true), (6, false), (3, false), (5, true), (0, false), (7, false)])
      (walkML (initML T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (6, false), (3, false), (7, false), (9, false), (4, false), (1, true), (2, true), (6, false), (3, false), (5, true), (0, false), (7, false)]) 9 false ptree_58 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_62 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false)]) 16
      (walkP (mulMask 10 H3760 T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false)])
      (walkML (initML H3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false)])
      (walkML (initML T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false)]) pcut_62 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_66 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true)]) 5
      (walkP (mulMask 10 H3760 T3760) [(0, true), (1, true), (2, true), (0, false), (1, true)])
      (walkML (initML H3760) [(0, true), (1, true), (2, true), (0, false), (1, true)])
      (walkML (initML T3760) [(0, true), (1, true), (2, true), (0, false), (1, true)]) pcut_66 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3760
