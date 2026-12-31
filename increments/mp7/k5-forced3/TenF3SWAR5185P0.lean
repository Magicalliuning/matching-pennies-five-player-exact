import TenF3SWAR5185Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR5185

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true), (0, true), (2, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false), (5, false), (0, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true), (8, false), (0, true), (1, false), (1, false), (2, true), (2, true), (3, true), (3, true), (4, true), (5, true), (8, true), (1, false), (6, true), (6, true), (6, true), (7, true), (2, true), (3, true)]) 50
      (walkP (mulMask 10 H5185 T5185) [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true), (0, true), (2, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false), (5, false), (0, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true), (8, false), (0, true), (1, false), (1, false), (2, true), (2, true), (3, true), (3, true), (4, true), (5, true), (8, true), (1, false), (6, true), (6, true), (6, true), (7, true), (2, true), (3, true)])
      (walkML (initML H5185) [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true), (0, true), (2, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false), (5, false), (0, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true), (8, false), (0, true), (1, false), (1, false), (2, true), (2, true), (3, true), (3, true), (4, true), (5, true), (8, true), (1, false), (6, true), (6, true), (6, true), (7, true), (2, true), (3, true)])
      (walkML (initML T5185) [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true), (0, true), (2, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false), (5, false), (0, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true), (8, false), (0, true), (1, false), (1, false), (2, true), (2, true), (3, true), (3, true), (4, true), (5, true), (8, true), (1, false), (6, true), (6, true), (6, true), (7, true), (2, true), (3, true)]) 7 true ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_3 :
    checkCutNonHoles allOrds_5185 faces_5185 (walkB rootBox [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true), (0, true), (2, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true)]) 17
      (walkP (mulMask 10 H5185 T5185) [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true), (0, true), (2, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true)])
      (walkML (initML H5185) [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true), (0, true), (2, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true)])
      (walkML (initML T5185) [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true), (0, true), (2, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true)]) pcut_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_6 :
    checkCutNonHoles allOrds_5185 faces_5185 (walkB rootBox [(0, false), (1, false), (4, false), (5, false)]) 4
      (walkP (mulMask 10 H5185 T5185) [(0, false), (1, false), (4, false), (5, false)])
      (walkML (initML H5185) [(0, false), (1, false), (4, false), (5, false)])
      (walkML (initML T5185) [(0, false), (1, false), (4, false), (5, false)]) pcut_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_9 :
    checkCutNonHoles allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, false), (3, true), (5, true)]) 21
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, false), (3, true), (5, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, false), (3, true), (5, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, false), (3, true), (5, true)]) pcut_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_12 :
    checkCutNonHoles allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true)]) 15
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true)]) pcut_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_15 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, false), (2, true), (9, true)]) 5
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, false), (2, true), (9, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, false), (2, true), (9, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, false), (2, true), (9, true)]) 8 false ptree_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_18 :
    checkCutNonHoles allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true), (8, false), (5, true), (7, true), (9, true), (1, true), (2, true), (0, true), (3, false), (5, true), (7, true), (9, true), (8, true)]) 18
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true), (8, false), (5, true), (7, true), (9, true), (1, true), (2, true), (0, true), (3, false), (5, true), (7, true), (9, true), (8, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true), (8, false), (5, true), (7, true), (9, true), (1, true), (2, true), (0, true), (3, false), (5, true), (7, true), (9, true), (8, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true), (8, false), (5, true), (7, true), (9, true), (1, true), (2, true), (0, true), (3, false), (5, true), (7, true), (9, true), (8, true)]) pcut_18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_21 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (4, true), (7, true), (8, false), (6, false), (1, true), (2, true), (0, true), (3, false), (5, true), (7, true), (8, true), (0, true), (5, true), (6, false), (7, true), (9, true), (1, false), (4, true), (9, true)]) 23
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, false), (4, true), (7, true), (8, false), (6, false), (1, true), (2, true), (0, true), (3, false), (5, true), (7, true), (8, true), (0, true), (5, true), (6, false), (7, true), (9, true), (1, false), (4, true), (9, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, false), (4, true), (7, true), (8, false), (6, false), (1, true), (2, true), (0, true), (3, false), (5, true), (7, true), (8, true), (0, true), (5, true), (6, false), (7, true), (9, true), (1, false), (4, true), (9, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, false), (4, true), (7, true), (8, false), (6, false), (1, true), (2, true), (0, true), (3, false), (5, true), (7, true), (8, true), (0, true), (5, true), (6, false), (7, true), (9, true), (1, false), (4, true), (9, true)]) 2 false ptree_21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_24 :
    checkCutNonHoles allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (4, true)]) 5
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, false), (4, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, false), (4, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, false), (4, true)]) pcut_24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_27 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true)]) 23
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true)]) 0 false ptree_27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_30 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (2, true), (3, true), (7, true), (9, true), (5, true), (8, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false)]) 24
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (2, true), (3, true), (7, true), (9, true), (5, true), (8, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (2, true), (3, true), (7, true), (9, true), (5, true), (8, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (2, true), (3, true), (7, true), (9, true), (5, true), (8, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false)]) 5 false ptree_30 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_33 :
    checkCutNonHoles allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false), (5, false), (4, true)]) 10
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false), (5, false), (4, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false), (5, false), (4, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false), (5, false), (4, true)]) pcut_33 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_36 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false), (5, false), (6, false), (9, true), (6, false), (1, false), (3, true), (7, false), (5, false), (6, false), (8, true), (0, false), (3, true), (4, false), (8, true), (9, true), (2, true), (1, false), (5, false)]) 31
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false), (5, false), (6, false), (9, true), (6, false), (1, false), (3, true), (7, false), (5, false), (6, false), (8, true), (0, false), (3, true), (4, false), (8, true), (9, true), (2, true), (1, false), (5, false)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false), (5, false), (6, false), (9, true), (6, false), (1, false), (3, true), (7, false), (5, false), (6, false), (8, true), (0, false), (3, true), (4, false), (8, true), (9, true), (2, true), (1, false), (5, false)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false), (5, false), (6, false), (9, true), (6, false), (1, false), (3, true), (7, false), (5, false), (6, false), (8, true), (0, false), (3, true), (4, false), (8, true), (9, true), (2, true), (1, false), (5, false)]) 6 false ptree_36 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_39 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false), (5, false), (6, false), (9, true), (6, false), (1, false), (3, true), (7, false), (5, false), (6, false), (8, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, false), (9, true)]) 32
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false), (5, false), (6, false), (9, true), (6, false), (1, false), (3, true), (7, false), (5, false), (6, false), (8, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, false), (9, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false), (5, false), (6, false), (9, true), (6, false), (1, false), (3, true), (7, false), (5, false), (6, false), (8, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, false), (9, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false), (5, false), (6, false), (9, true), (6, false), (1, false), (3, true), (7, false), (5, false), (6, false), (8, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, false), (9, true)]) 7 false ptree_39 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_42 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true)]) 8
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true)]) 0 true ptree_42 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_45 :
    checkCutNonHoles allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true)]) 5
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true)]) pcut_45 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR5185
