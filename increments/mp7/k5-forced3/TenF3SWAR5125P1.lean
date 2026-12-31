import TenF3SWAR5125Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR5125

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, false), (1, false), (8, true)]) 3
      (walkP (mulMask 10 H5125 T5125) [(0, false), (1, false), (8, true)])
      (walkML (initML H5125) [(0, false), (1, false), (8, true)])
      (walkML (initML T5125) [(0, false), (1, false), (8, true)]) 4 false ptree_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_3 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true), (2, true), (3, true), (5, true), (7, true), (8, false), (9, true)]) 24
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true), (2, true), (3, true), (5, true), (7, true), (8, false), (9, true)])
      (walkML (initML H5125) [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true), (2, true), (3, true), (5, true), (7, true), (8, false), (9, true)])
      (walkML (initML T5125) [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true), (2, true), (3, true), (5, true), (7, true), (8, false), (9, true)]) 4 true ptree_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_5 :
    checkCutNonHoles allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, false), (2, false), (8, false)]) 5
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, false), (2, false), (8, false)])
      (walkML (initML H5125) [(0, true), (1, false), (3, false), (2, false), (8, false)])
      (walkML (initML T5125) [(0, true), (1, false), (3, false), (2, false), (8, false)]) pcut_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true), (8, false), (5, true), (7, true), (9, true), (1, true), (2, true), (8, true), (0, true), (0, true)]) 15
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true), (8, false), (5, true), (7, true), (9, true), (1, true), (2, true), (8, true), (0, true), (0, true)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true), (8, false), (5, true), (7, true), (9, true), (1, true), (2, true), (8, true), (0, true), (0, true)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true), (8, false), (5, true), (7, true), (9, true), (1, true), (2, true), (8, true), (0, true), (0, true)]) 3 false ptree_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (4, true), (8, false), (1, true), (2, true), (8, true), (7, true), (0, true), (0, true), (3, false), (5, true), (5, true), (7, true), (9, true), (1, false), (9, true), (2, false), (3, false), (5, true), (7, true), (8, true), (9, true)]) 25
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, false), (4, true), (8, false), (1, true), (2, true), (8, true), (7, true), (0, true), (0, true), (3, false), (5, true), (5, true), (7, true), (9, true), (1, false), (9, true), (2, false), (3, false), (5, true), (7, true), (8, true), (9, true)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, false), (4, true), (8, false), (1, true), (2, true), (8, true), (7, true), (0, true), (0, true), (3, false), (5, true), (5, true), (7, true), (9, true), (1, false), (9, true), (2, false), (3, false), (5, true), (7, true), (8, true), (9, true)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, false), (4, true), (8, false), (1, true), (2, true), (8, true), (7, true), (0, true), (0, true), (3, false), (5, true), (5, true), (7, true), (9, true), (1, false), (9, true), (2, false), (3, false), (5, true), (7, true), (8, true), (9, true)]) 4 true ptree_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_11 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (4, true), (8, false), (1, true), (2, true), (8, true), (7, true), (0, true), (0, true), (3, false), (5, true), (5, true), (7, true), (9, true), (1, false), (9, true), (2, true), (3, false), (5, true), (7, true), (8, false), (9, true)]) 25
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, false), (4, true), (8, false), (1, true), (2, true), (8, true), (7, true), (0, true), (0, true), (3, false), (5, true), (5, true), (7, true), (9, true), (1, false), (9, true), (2, true), (3, false), (5, true), (7, true), (8, false), (9, true)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, false), (4, true), (8, false), (1, true), (2, true), (8, true), (7, true), (0, true), (0, true), (3, false), (5, true), (5, true), (7, true), (9, true), (1, false), (9, true), (2, true), (3, false), (5, true), (7, true), (8, false), (9, true)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, false), (4, true), (8, false), (1, true), (2, true), (8, true), (7, true), (0, true), (0, true), (3, false), (5, true), (5, true), (7, true), (9, true), (1, false), (9, true), (2, true), (3, false), (5, true), (7, true), (8, false), (9, true)]) 4 true ptree_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_13 :
    checkCutNonHoles allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (4, true), (8, false)]) 6
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, false), (4, true), (8, false)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, false), (4, true), (8, false)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, false), (4, true), (8, false)]) pcut_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_15 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, false)]) 5
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, true), (9, false)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, true), (9, false)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, true), (9, false)]) 4 true ptree_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_17 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (0, true), (8, true)]) 25
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (0, true), (8, true)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (0, true), (8, true)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (0, true), (8, true)]) 2 false ptree_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_19 :
    checkCutNonHoles allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false)]) 18
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true), (7, false)]) pcut_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_21 :
    checkCutNonHoles allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false)]) 8
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false)]) pcut_21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_23 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false), (1, false), (4, false), (5, false), (9, true), (1, false), (3, true), (6, false), (7, false), (5, false), (6, false), (8, true), (0, true), (8, true), (2, false), (1, false), (3, true), (4, false), (5, false), (6, false)]) 31
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false), (1, false), (4, false), (5, false), (9, true), (1, false), (3, true), (6, false), (7, false), (5, false), (6, false), (8, true), (0, true), (8, true), (2, false), (1, false), (3, true), (4, false), (5, false), (6, false)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false), (1, false), (4, false), (5, false), (9, true), (1, false), (3, true), (6, false), (7, false), (5, false), (6, false), (8, true), (0, true), (8, true), (2, false), (1, false), (3, true), (4, false), (5, false), (6, false)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false), (1, false), (4, false), (5, false), (9, true), (1, false), (3, true), (6, false), (7, false), (5, false), (6, false), (8, true), (0, true), (8, true), (2, false), (1, false), (3, true), (4, false), (5, false), (6, false)]) 9 true ptree_23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_25 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false), (1, false), (4, false), (5, false), (9, true), (1, false), (3, true), (6, false), (7, false), (5, false), (6, false), (8, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, false), (9, true)]) 32
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false), (1, false), (4, false), (5, false), (9, true), (1, false), (3, true), (6, false), (7, false), (5, false), (6, false), (8, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, false), (9, true)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false), (1, false), (4, false), (5, false), (9, true), (1, false), (3, true), (6, false), (7, false), (5, false), (6, false), (8, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, false), (9, true)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false), (1, false), (4, false), (5, false), (9, true), (1, false), (3, true), (6, false), (7, false), (5, false), (6, false), (8, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, false), (9, true)]) 7 false ptree_25 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_27 :
    checkCutNonHoles allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false)]) 12
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false)]) pcut_27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_29 :
    checkCutNonHoles allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false)]) 8
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false)]) pcut_29 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_31 :
    checkCutNonHoles allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, true)]) 4
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, true)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, true)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, true)]) pcut_31 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_33 :
    checkCutNonHoles allOrds_5125 faces_5125 (walkB rootBox [(0, true)]) 1
      (walkP (mulMask 10 H5125 T5125) [(0, true)])
      (walkML (initML H5125) [(0, true)])
      (walkML (initML T5125) [(0, true)]) pcut_33 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR5125
