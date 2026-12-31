import TenF3SWAR3760Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3760

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_1 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, false), (3, false), (6, false), (4, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, false), (1, true), (2, true), (7, true), (8, true), (9, true), (4, true), (1, true), (5, false), (7, true), (8, true), (9, true), (3, false), (4, false), (0, false), (1, true), (2, true), (5, false), (7, true)]) 31
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, false), (3, false), (6, false), (4, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, false), (1, true), (2, true), (7, true), (8, true), (9, true), (4, true), (1, true), (5, false), (7, true), (8, true), (9, true), (3, false), (4, false), (0, false), (1, true), (2, true), (5, false), (7, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, false), (3, false), (6, false), (4, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, false), (1, true), (2, true), (7, true), (8, true), (9, true), (4, true), (1, true), (5, false), (7, true), (8, true), (9, true), (3, false), (4, false), (0, false), (1, true), (2, true), (5, false), (7, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, false), (3, false), (6, false), (4, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, false), (1, true), (2, true), (7, true), (8, true), (9, true), (4, true), (1, true), (5, false), (7, true), (8, true), (9, true), (3, false), (4, false), (0, false), (1, true), (2, true), (5, false), (7, true)]) pcut_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_5 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true), (1, false)]) 9
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true), (1, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true), (1, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true), (1, false)]) 9 true ptree_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, false), (2, true), (9, true)]) 10
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, false), (2, true), (9, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, false), (2, true), (9, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, false), (2, true), (9, true)]) 1 true ptree_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_13 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, false)]) 10
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, false)]) 2 true ptree_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_17 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, false)]) 10
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, false)]) pcut_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_21 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (4, false), (1, true), (2, true)]) 8
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, false), (1, true), (2, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, false), (1, true), (2, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, false), (1, true), (2, true)]) 7 false ptree_21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_25 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (1, true), (2, true), (6, false), (3, false), (7, false), (9, false)]) 21
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (1, true), (2, true), (6, false), (3, false), (7, false), (9, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (1, true), (2, true), (6, false), (3, false), (7, false), (9, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (1, true), (2, true), (6, false), (3, false), (7, false), (9, false)]) 4 false ptree_25 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_29 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true)]) 6
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true)]) 6 true ptree_29 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_33 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (9, false)]) 8
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (9, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (9, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (9, false)]) 2 false ptree_33 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_37 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, false), (3, false), (6, false), (4, false), (7, true), (8, true), (5, false), (3, true), (6, true), (7, true), (8, true), (9, true), (4, true), (5, false), (7, true), (8, true), (9, true), (3, false), (4, false)]) 27
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, false), (3, false), (6, false), (4, false), (7, true), (8, true), (5, false), (3, true), (6, true), (7, true), (8, true), (9, true), (4, true), (5, false), (7, true), (8, true), (9, true), (3, false), (4, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, false), (3, false), (6, false), (4, false), (7, true), (8, true), (5, false), (3, true), (6, true), (7, true), (8, true), (9, true), (4, true), (5, false), (7, true), (8, true), (9, true), (3, false), (4, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, false), (3, false), (6, false), (4, false), (7, true), (8, true), (5, false), (3, true), (6, true), (7, true), (8, true), (9, true), (4, true), (5, false), (7, true), (8, true), (9, true), (3, false), (4, false)]) 1 true ptree_37 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_41 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, true), (9, false)]) 10
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, true), (9, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, true), (9, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, true), (9, false)]) pcut_41 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_45 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (9, false), (2, true)]) 9
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (9, false), (2, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (9, false), (2, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (9, false), (2, true)]) 2 true ptree_45 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_49 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (1, true)]) 8
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (1, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (1, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (1, true)]) 2 false ptree_49 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_53 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true)]) 7
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true)]) pcut_53 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_57 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, false)]) 3
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, false)]) pcut_57 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_61 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (6, false), (3, false), (7, false), (9, false), (4, true), (2, true), (5, true)]) 24
      (walkP (mulMask 10 H3760 T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (6, false), (3, false), (7, false), (9, false), (4, true), (2, true), (5, true)])
      (walkML (initML H3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (6, false), (3, false), (7, false), (9, false), (4, true), (2, true), (5, true)])
      (walkML (initML T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (6, false), (3, false), (7, false), (9, false), (4, true), (2, true), (5, true)]) pcut_61 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_65 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false)]) 7
      (walkP (mulMask 10 H3760 T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false)])
      (walkML (initML H3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false)])
      (walkML (initML T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false)]) pcut_65 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_69 :
    checkCutNonHoles allOrds_3760 faces_3760 rootBox 0 (mulMask 10 H3760 T3760) (initML H3760) (initML T3760) pcut_69 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3760
