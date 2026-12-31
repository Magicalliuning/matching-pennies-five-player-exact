import TenF3SWAR3760Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3760

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_3 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, false), (3, false), (6, false), (4, false), (5, false), (7, true), (8, true), (9, true), (3, true)]) 11
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, false), (3, false), (6, false), (4, false), (5, false), (7, true), (8, true), (9, true), (3, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, false), (3, false), (6, false), (4, false), (5, false), (7, true), (8, true), (9, true), (3, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, false), (3, false), (6, false), (4, false), (5, false), (7, true), (8, true), (9, true), (3, true)]) pcut_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_7 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true), (1, true)]) 9
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true), (1, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true), (1, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true), (1, true)]) pcut_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_11 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false), (1, true), (2, true)]) 11
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false), (1, true), (2, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false), (1, true), (2, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false), (1, true), (2, true)]) 4 true ptree_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_15 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, true), (2, true)]) 11
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, true), (2, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, true), (2, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, true), (2, true)]) 0 false ptree_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_19 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, false)]) 8
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, false)]) pcut_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_23 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, false), (3, false), (5, false)]) 10
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, false), (3, false), (5, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, false), (3, false), (5, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, false), (3, false), (5, false)]) 9 true ptree_23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_27 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true), (3, false), (5, true)]) 10
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true), (3, false), (5, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true), (3, false), (5, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true), (3, false), (5, true)]) pcut_27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_31 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false)]) 5
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, false)]) pcut_31 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_35 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, false), (2, true), (9, false)]) 10
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, false), (2, true), (9, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, false), (2, true), (9, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, false), (2, true), (9, false)]) pcut_35 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_39 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, false), (3, false), (6, false), (4, false), (7, true)]) 13
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, false), (3, false), (6, false), (4, false), (7, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, false), (3, false), (6, false), (4, false), (7, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, false), (3, false), (6, false), (4, false), (7, true)]) pcut_39 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_43 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true)]) 8
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true)]) pcut_43 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_47 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (1, true), (2, true), (9, false)]) 10
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (1, true), (2, true), (9, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (1, true), (2, true), (9, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (1, true), (2, true), (9, false)]) 2 true ptree_47 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_51 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false)]) 7
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false)]) pcut_51 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_55 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false)]) 5
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false)]) pcut_55 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_59 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (6, false), (3, false), (7, false), (9, false), (4, true), (2, true), (5, false), (0, false), (1, true), (6, false), (3, false), (7, false), (9, false)]) 30
      (walkP (mulMask 10 H3760 T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (6, false), (3, false), (7, false), (9, false), (4, true), (2, true), (5, false), (0, false), (1, true), (6, false), (3, false), (7, false), (9, false)])
      (walkML (initML H3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (6, false), (3, false), (7, false), (9, false), (4, true), (2, true), (5, false), (0, false), (1, true), (6, false), (3, false), (7, false), (9, false)])
      (walkML (initML T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (6, false), (3, false), (7, false), (9, false), (4, true), (2, true), (5, false), (0, false), (1, true), (6, false), (3, false), (7, false), (9, false)]) 8 true ptree_59 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_63 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true)]) 12
      (walkP (mulMask 10 H3760 T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true)])
      (walkML (initML H3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true)])
      (walkML (initML T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true)]) pcut_63 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_67 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, true), (1, true), (2, true), (0, false)]) 4
      (walkP (mulMask 10 H3760 T3760) [(0, true), (1, true), (2, true), (0, false)])
      (walkML (initML H3760) [(0, true), (1, true), (2, true), (0, false)])
      (walkML (initML T3760) [(0, true), (1, true), (2, true), (0, false)]) pcut_67 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3760
