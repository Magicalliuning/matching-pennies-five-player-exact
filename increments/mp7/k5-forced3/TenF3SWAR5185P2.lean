import TenF3SWAR5185Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR5185

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_2 :
    checkCutNonHoles allOrds_5185 faces_5185 (walkB rootBox [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true), (0, true), (2, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false), (5, false)]) 25
      (walkP (mulMask 10 H5185 T5185) [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true), (0, true), (2, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false), (5, false)])
      (walkML (initML H5185) [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true), (0, true), (2, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false), (5, false)])
      (walkML (initML T5185) [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true), (0, true), (2, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false), (5, false)]) pcut_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_5 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, false), (1, false), (4, false), (5, false)]) 4
      (walkP (mulMask 10 H5185 T5185) [(0, false), (1, false), (4, false), (5, false)])
      (walkML (initML H5185) [(0, false), (1, false), (4, false), (5, false)])
      (walkML (initML T5185) [(0, false), (1, false), (4, false), (5, false)]) 8 true ptree_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, false), (3, true), (5, true), (7, true), (8, false), (9, true), (4, true), (4, true), (4, true), (6, false), (0, true), (1, true), (2, true), (8, true), (3, true)]) 33
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, false), (3, true), (5, true), (7, true), (8, false), (9, true), (4, true), (4, true), (4, true), (6, false), (0, true), (1, true), (2, true), (8, true), (3, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, false), (3, true), (5, true), (7, true), (8, false), (9, true), (4, true), (4, true), (4, true), (6, false), (0, true), (1, true), (2, true), (8, true), (3, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, false), (3, true), (5, true), (7, true), (8, false), (9, true), (4, true), (4, true), (4, true), (6, false), (0, true), (1, true), (2, true), (8, true), (3, true)]) 4 true ptree_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_11 :
    checkCutNonHoles allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, true), (3, true), (5, true), (7, true), (8, false)]) 23
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, true), (3, true), (5, true), (7, true), (8, false)])
      (walkML (initML H5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, true), (3, true), (5, true), (7, true), (8, false)])
      (walkML (initML T5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, true), (3, true), (5, true), (7, true), (8, false)]) pcut_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_14 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, false), (2, false)]) 4
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, false), (2, false)])
      (walkML (initML H5185) [(0, true), (1, false), (3, false), (2, false)])
      (walkML (initML T5185) [(0, true), (1, false), (3, false), (2, false)]) 8 true ptree_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_17 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true), (8, false), (5, true), (7, true), (9, true), (1, true), (2, true), (0, true), (3, false), (5, true), (7, true), (9, true), (8, true), (0, true), (4, false), (5, true), (7, true), (9, true), (1, false), (6, true)]) 25
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true), (8, false), (5, true), (7, true), (9, true), (1, true), (2, true), (0, true), (3, false), (5, true), (7, true), (9, true), (8, true), (0, true), (4, false), (5, true), (7, true), (9, true), (1, false), (6, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true), (8, false), (5, true), (7, true), (9, true), (1, true), (2, true), (0, true), (3, false), (5, true), (7, true), (9, true), (8, true), (0, true), (4, false), (5, true), (7, true), (9, true), (1, false), (6, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true), (8, false), (5, true), (7, true), (9, true), (1, true), (2, true), (0, true), (3, false), (5, true), (7, true), (9, true), (8, true), (0, true), (4, false), (5, true), (7, true), (9, true), (1, false), (6, true)]) 2 false ptree_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_20 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (4, false)]) 5
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, false), (4, false)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, false), (4, false)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, false), (4, false)]) 6 false ptree_20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_23 :
    checkCutNonHoles allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (4, true), (7, true), (8, false), (6, false)]) 8
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, false), (4, true), (7, true), (8, false), (6, false)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, false), (4, true), (7, true), (8, false), (6, false)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, false), (4, true), (7, true), (8, false), (6, false)]) pcut_23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_26 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (0, true), (8, true)]) 25
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (0, true), (8, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (0, true), (8, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (0, true), (8, true)]) 2 false ptree_26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_29 :
    checkCutNonHoles allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true), (0, false)]) 11
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true), (0, false)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true), (0, false)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true), (0, false)]) pcut_29 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_32 :
    checkCutNonHoles allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (2, true), (3, true), (7, true), (9, true), (5, true), (8, true)]) 17
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (2, true), (3, true), (7, true), (9, true), (5, true), (8, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (2, true), (3, true), (7, true), (9, true), (5, true), (8, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (2, true), (3, true), (7, true), (9, true), (5, true), (8, true)]) pcut_32 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_35 :
    checkCutNonHoles allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false)]) 7
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false)]) pcut_35 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_38 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false), (5, false), (6, false), (9, true), (6, false), (1, false), (3, true), (7, false), (5, false), (6, false), (8, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, false), (9, true), (7, true), (0, false), (2, false), (7, false), (1, false), (1, false), (3, true), (3, true), (3, true), (4, false), (5, false), (5, false), (6, false), (6, false), (8, true)]) 47
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false), (5, false), (6, false), (9, true), (6, false), (1, false), (3, true), (7, false), (5, false), (6, false), (8, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, false), (9, true), (7, true), (0, false), (2, false), (7, false), (1, false), (1, false), (3, true), (3, true), (3, true), (4, false), (5, false), (5, false), (6, false), (6, false), (8, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false), (5, false), (6, false), (9, true), (6, false), (1, false), (3, true), (7, false), (5, false), (6, false), (8, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, false), (9, true), (7, true), (0, false), (2, false), (7, false), (1, false), (1, false), (3, true), (3, true), (3, true), (4, false), (5, false), (5, false), (6, false), (6, false), (8, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false), (5, false), (6, false), (9, true), (6, false), (1, false), (3, true), (7, false), (5, false), (6, false), (8, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, false), (9, true), (7, true), (0, false), (2, false), (7, false), (1, false), (1, false), (3, true), (3, true), (3, true), (4, false), (5, false), (5, false), (6, false), (6, false), (8, true)]) 8 true ptree_38 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_41 :
    checkCutNonHoles allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false)]) 13
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false)]) pcut_41 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_44 :
    checkCutNonHoles allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true)]) 6
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true)]) pcut_44 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_47 :
    checkCutNonHoles allOrds_5185 faces_5185 rootBox 0 (mulMask 10 H5185 T5185) (initML H5185) (initML T5185) pcut_47 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR5185
