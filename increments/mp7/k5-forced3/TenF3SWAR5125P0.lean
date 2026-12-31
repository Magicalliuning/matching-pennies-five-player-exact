import TenF3SWAR5125Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR5125

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, false), (1, false), (8, true), (4, true)]) 4
      (walkP (mulMask 10 H5125 T5125) [(0, false), (1, false), (8, true), (4, true)])
      (walkML (initML H5125) [(0, false), (1, false), (8, true), (4, true)])
      (walkML (initML T5125) [(0, false), (1, false), (8, true), (4, true)]) 2 true ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_2 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true), (2, false), (3, true), (5, true), (7, true)]) 22
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true), (2, false), (3, true), (5, true), (7, true)])
      (walkML (initML H5125) [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true), (2, false), (3, true), (5, true), (7, true)])
      (walkML (initML T5125) [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true), (2, false), (3, true), (5, true), (7, true)]) 8 true ptree_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_4 :
    checkCutNonHoles allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true), (2, true)]) 19
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true), (2, true)])
      (walkML (initML H5125) [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true), (2, true)])
      (walkML (initML T5125) [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true), (2, true)]) pcut_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_6 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, false), (2, true)]) 4
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, false), (2, true)])
      (walkML (initML H5125) [(0, true), (1, false), (3, false), (2, true)])
      (walkML (initML T5125) [(0, true), (1, false), (3, false), (2, true)]) 9 true ptree_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_8 :
    checkCutNonHoles allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true)]) 6
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true)]) pcut_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (4, true), (8, false), (1, true), (2, true), (8, true), (7, true), (0, true), (0, true), (3, false), (5, true), (5, true), (7, true), (9, true), (1, false), (9, true), (2, false), (3, false), (5, true), (7, true)]) 23
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, false), (4, true), (8, false), (1, true), (2, true), (8, true), (7, true), (0, true), (0, true), (3, false), (5, true), (5, true), (7, true), (9, true), (1, false), (9, true), (2, false), (3, false), (5, true), (7, true)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, false), (4, true), (8, false), (1, true), (2, true), (8, true), (7, true), (0, true), (0, true), (3, false), (5, true), (5, true), (7, true), (9, true), (1, false), (9, true), (2, false), (3, false), (5, true), (7, true)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, false), (4, true), (8, false), (1, true), (2, true), (8, true), (7, true), (0, true), (0, true), (3, false), (5, true), (5, true), (7, true), (9, true), (1, false), (9, true), (2, false), (3, false), (5, true), (7, true)]) 8 false ptree_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_12 :
    checkCutNonHoles allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (4, true), (8, false), (1, true), (2, true), (8, true), (7, true), (0, true), (0, true), (3, false), (5, true), (5, true), (7, true), (9, true), (1, false), (9, true), (2, true)]) 20
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, false), (4, true), (8, false), (1, true), (2, true), (8, true), (7, true), (0, true), (0, true), (3, false), (5, true), (5, true), (7, true), (9, true), (1, false), (9, true), (2, true)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, false), (4, true), (8, false), (1, true), (2, true), (8, true), (7, true), (0, true), (0, true), (3, false), (5, true), (5, true), (7, true), (9, true), (1, false), (9, true), (2, true)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, false), (4, true), (8, false), (1, true), (2, true), (8, true), (7, true), (0, true), (0, true), (3, false), (5, true), (5, true), (7, true), (9, true), (1, false), (9, true), (2, true)]) pcut_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_14 :
    checkCutNonHoles allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (4, true)]) 5
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, false), (4, true)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, false), (4, true)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, false), (4, true)]) pcut_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_16 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, true), (5, false), (6, false), (9, true)]) 32
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, true), (5, false), (6, false), (9, true)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, true), (5, false), (6, false), (9, true)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, true), (5, false), (6, false), (9, true)]) 7 true ptree_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_18 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true)]) 23
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true)]) 0 false ptree_18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_20 :
    checkCutNonHoles allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false)]) 11
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false)]) pcut_20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_22 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false), (1, false), (4, false), (5, false), (9, true), (1, false), (3, true), (6, false), (7, false), (5, false), (6, false), (8, true), (0, false), (3, true), (8, true), (9, true), (2, true), (1, false), (4, false), (5, false)]) 31
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false), (1, false), (4, false), (5, false), (9, true), (1, false), (3, true), (6, false), (7, false), (5, false), (6, false), (8, true), (0, false), (3, true), (8, true), (9, true), (2, true), (1, false), (4, false), (5, false)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false), (1, false), (4, false), (5, false), (9, true), (1, false), (3, true), (6, false), (7, false), (5, false), (6, false), (8, true), (0, false), (3, true), (8, true), (9, true), (2, true), (1, false), (4, false), (5, false)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false), (1, false), (4, false), (5, false), (9, true), (1, false), (3, true), (6, false), (7, false), (5, false), (6, false), (8, true), (0, false), (3, true), (8, true), (9, true), (2, true), (1, false), (4, false), (5, false)]) 6 false ptree_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_24 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false), (1, false), (4, false), (5, false), (9, true), (1, false), (3, true), (6, false), (7, false), (5, false), (6, false), (8, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, false), (9, true), (7, true), (0, false), (2, false), (7, false), (1, false), (1, false), (3, true), (3, true), (3, true), (4, false), (5, false), (5, false), (6, false), (6, false), (8, true)]) 47
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false), (1, false), (4, false), (5, false), (9, true), (1, false), (3, true), (6, false), (7, false), (5, false), (6, false), (8, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, false), (9, true), (7, true), (0, false), (2, false), (7, false), (1, false), (1, false), (3, true), (3, true), (3, true), (4, false), (5, false), (5, false), (6, false), (6, false), (8, true)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false), (1, false), (4, false), (5, false), (9, true), (1, false), (3, true), (6, false), (7, false), (5, false), (6, false), (8, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, false), (9, true), (7, true), (0, false), (2, false), (7, false), (1, false), (1, false), (3, true), (3, true), (3, true), (4, false), (5, false), (5, false), (6, false), (6, false), (8, true)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false), (1, false), (4, false), (5, false), (9, true), (1, false), (3, true), (6, false), (7, false), (5, false), (6, false), (8, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, false), (9, true), (7, true), (0, false), (2, false), (7, false), (1, false), (1, false), (3, true), (3, true), (3, true), (4, false), (5, false), (5, false), (6, false), (6, false), (8, true)]) 8 true ptree_24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_26 :
    checkCutNonHoles allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false), (1, false), (4, false), (5, false), (9, true), (1, false), (3, true), (6, false), (7, false)]) 20
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false), (1, false), (4, false), (5, false), (9, true), (1, false), (3, true), (6, false), (7, false)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false), (1, false), (4, false), (5, false), (9, true), (1, false), (3, true), (6, false), (7, false)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false), (1, false), (4, false), (5, false), (9, true), (1, false), (3, true), (6, false), (7, false)]) pcut_26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_28 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true)]) 9
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true)]) 0 true ptree_28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_30 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true)]) 5
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, true), (9, true)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, true), (9, true)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, true), (9, true)]) 8 false ptree_30 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_32 :
    checkCutNonHoles allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, false)]) 3
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, false)])
      (walkML (initML H5125) [(0, true), (1, false), (3, false)])
      (walkML (initML T5125) [(0, true), (1, false), (3, false)]) pcut_32 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_34 :
    checkCutNonHoles allOrds_5125 faces_5125 rootBox 0 (mulMask 10 H5125 T5125) (initML H5125) (initML T5125) pcut_34 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR5125
