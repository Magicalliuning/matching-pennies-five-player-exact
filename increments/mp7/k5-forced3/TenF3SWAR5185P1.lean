import TenF3SWAR5185Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR5185

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true), (0, true), (2, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false), (5, true), (0, true), (1, false), (2, true), (3, true), (6, true)]) 30
      (walkP (mulMask 10 H5185 T5185) [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true), (0, true), (2, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false), (5, true), (0, true), (1, false), (2, true), (3, true), (6, true)])
      (walkML (initML H5185) [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true), (0, true), (2, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false), (5, true), (0, true), (1, false), (2, true), (3, true), (6, true)])
      (walkML (initML T5185) [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true), (0, true), (2, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false), (5, true), (0, true), (1, false), (2, true), (3, true), (6, true)]) 7 true ptree_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_4 :
    checkCutNonHoles allOrds_5185 faces_5185 (walkB rootBox [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true)]) 9
      (walkP (mulMask 10 H5185 T5185) [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true)])
      (walkML (initML H5185) [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true)])
      (walkML (initML T5185) [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true)]) pcut_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, false), (3, true), (5, true), (7, true), (8, false), (9, true), (4, false), (4, false)]) 26
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, false), (3, true), (5, true), (7, true), (8, false), (9, true), (4, false), (4, false)])
      (walkML (initML H5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, false), (3, true), (5, true), (7, true), (8, false), (9, true), (4, false), (4, false)])
      (walkML (initML T5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, false), (3, true), (5, true), (7, true), (8, false), (9, true), (4, false), (4, false)]) 4 false ptree_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, true), (3, true), (5, true), (7, true), (8, false), (9, true)]) 24
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, true), (3, true), (5, true), (7, true), (8, false), (9, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, true), (3, true), (5, true), (7, true), (8, false), (9, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, true), (3, true), (5, true), (7, true), (8, false), (9, true)]) 4 true ptree_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_13 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true)]) 10
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true)]) 1 false ptree_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_16 :
    checkCutNonHoles allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, false), (2, true)]) 4
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, false), (2, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, false), (2, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, false), (2, true)]) pcut_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_19 :
    checkCutNonHoles allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true), (8, false), (5, true)]) 8
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true), (8, false), (5, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true), (8, false), (5, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true), (8, false), (5, true)]) pcut_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_22 :
    checkCutNonHoles allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (4, true), (7, true), (8, false), (6, false), (1, true), (2, true), (0, true), (3, false), (5, true), (7, true), (8, true)]) 15
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, false), (4, true), (7, true), (8, false), (6, false), (1, true), (2, true), (0, true), (3, false), (5, true), (7, true), (8, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, false), (4, true), (7, true), (8, false), (6, false), (1, true), (2, true), (0, true), (3, false), (5, true), (7, true), (8, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, false), (4, true), (7, true), (8, false), (6, false), (1, true), (2, true), (0, true), (3, false), (5, true), (7, true), (8, true)]) pcut_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_25 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, true), (5, false), (6, false), (9, true)]) 32
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, true), (5, false), (6, false), (9, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, true), (5, false), (6, false), (9, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, true), (5, false), (6, false), (9, true)]) 7 true ptree_25 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_28 :
    checkCutNonHoles allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false)]) 18
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false)]) pcut_28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_31 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (2, true), (3, true), (7, true), (9, true), (5, true), (8, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true)]) 23
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (2, true), (3, true), (7, true), (9, true), (5, true), (8, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (2, true), (3, true), (7, true), (9, true), (5, true), (8, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (2, true), (3, true), (7, true), (9, true), (5, true), (8, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true)]) 4 true ptree_31 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_34 :
    checkCutNonHoles allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false)]) 8
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false)]) pcut_34 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_37 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false), (5, false), (6, false), (9, true), (6, false), (1, false), (3, true), (7, false), (5, false), (6, false), (8, true), (0, true), (8, true), (2, false), (1, false), (3, true), (4, false), (5, false), (6, false)]) 31
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false), (5, false), (6, false), (9, true), (6, false), (1, false), (3, true), (7, false), (5, false), (6, false), (8, true), (0, true), (8, true), (2, false), (1, false), (3, true), (4, false), (5, false), (6, false)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false), (5, false), (6, false), (9, true), (6, false), (1, false), (3, true), (7, false), (5, false), (6, false), (8, true), (0, true), (8, true), (2, false), (1, false), (3, true), (4, false), (5, false), (6, false)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false), (5, false), (6, false), (9, true), (6, false), (1, false), (3, true), (7, false), (5, false), (6, false), (8, true), (0, true), (8, true), (2, false), (1, false), (3, true), (4, false), (5, false), (6, false)]) 9 true ptree_37 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_40 :
    checkCutNonHoles allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false), (5, false), (6, false), (9, true), (6, false), (1, false), (3, true), (7, false)]) 20
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false), (5, false), (6, false), (9, true), (6, false), (1, false), (3, true), (7, false)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false), (5, false), (6, false), (9, true), (6, false), (1, false), (3, true), (7, false)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false), (5, false), (6, false), (9, true), (6, false), (1, false), (3, true), (7, false)]) pcut_40 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_43 :
    checkCutNonHoles allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true)]) 8
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true)]) pcut_43 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_46 :
    checkCutNonHoles allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true)]) 3
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true)]) pcut_46 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR5185
