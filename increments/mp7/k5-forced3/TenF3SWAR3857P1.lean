import TenF3SWAR3857Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3857

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (4, false), (5, true)]) 6
      (walkP (mulMask 10 H3857 T3857) [(0, false), (0, true), (1, true), (3, true), (4, false), (5, true)])
      (walkML (initML H3857) [(0, false), (0, true), (1, true), (3, true), (4, false), (5, true)])
      (walkML (initML T3857) [(0, false), (0, true), (1, true), (3, true), (4, false), (5, true)]) 9 true ptree_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_3 :
    checkCutNonHoles allOrds_3857 faces_3857 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (4, true)]) 5
      (walkP (mulMask 10 H3857 T3857) [(0, false), (0, true), (1, true), (3, true), (4, true)])
      (walkML (initML H3857) [(0, false), (0, true), (1, true), (3, true), (4, true)])
      (walkML (initML T3857) [(0, false), (0, true), (1, true), (3, true), (4, true)]) pcut_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_5 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true)]) 6
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true)])
      (walkML (initML H3857) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true)])
      (walkML (initML T3857) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true)]) 1 true ptree_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, false), (3, true), (7, true), (0, true)]) 5
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, false), (3, true), (7, true), (0, true)])
      (walkML (initML H3857) [(0, true), (1, false), (3, true), (7, true), (0, true)])
      (walkML (initML T3857) [(0, true), (1, false), (3, true), (7, true), (0, true)]) 3 true ptree_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_9 :
    checkCutNonHoles allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, false), (3, false)]) 3
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, false), (3, false)])
      (walkML (initML H3857) [(0, true), (1, false), (3, false)])
      (walkML (initML T3857) [(0, true), (1, false), (3, false)]) pcut_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_11 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, false), (7, false)]) 6
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false), (6, false), (7, false)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false), (6, false), (7, false)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false), (6, false), (7, false)]) 2 true ptree_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_13 :
    checkCutNonHoles allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (0, false)]) 7
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (0, false)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (0, false)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (0, false)]) pcut_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_15 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true), (6, false), (7, false), (2, true), (2, true), (2, true), (3, true), (4, false), (4, false), (5, true), (7, false), (7, false), (8, true), (9, true)]) 24
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true), (6, false), (7, false), (2, true), (2, true), (2, true), (3, true), (4, false), (4, false), (5, true), (7, false), (7, false), (8, true), (9, true)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true), (6, false), (7, false), (2, true), (2, true), (2, true), (3, true), (4, false), (4, false), (5, true), (7, false), (7, false), (8, true), (9, true)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true), (6, false), (7, false), (2, true), (2, true), (2, true), (3, true), (4, false), (4, false), (5, true), (7, false), (7, false), (8, true), (9, true)]) 0 false ptree_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_17 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false)]) 9
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false)]) 0 true ptree_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_19 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, false), (3, true), (8, true), (1, true), (2, true), (4, false), (5, false), (7, false), (9, true)]) 33
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, false), (3, true), (8, true), (1, true), (2, true), (4, false), (5, false), (7, false), (9, true)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, false), (3, true), (8, true), (1, true), (2, true), (4, false), (5, false), (7, false), (9, true)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, false), (3, true), (8, true), (1, true), (2, true), (4, false), (5, false), (7, false), (9, true)]) 6 true ptree_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_21 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true), (1, true), (2, true), (3, true), (4, false), (5, false), (7, false), (9, true), (6, true), (0, false), (1, false), (6, false), (2, true), (2, true), (3, true), (3, true), (3, true), (4, false), (4, false), (5, false)]) 45
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true), (1, true), (2, true), (3, true), (4, false), (5, false), (7, false), (9, true), (6, true), (0, false), (1, false), (6, false), (2, true), (2, true), (3, true), (3, true), (3, true), (4, false), (4, false), (5, false)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true), (1, true), (2, true), (3, true), (4, false), (5, false), (7, false), (9, true), (6, true), (0, false), (1, false), (6, false), (2, true), (2, true), (3, true), (3, true), (3, true), (4, false), (4, false), (5, false)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true), (1, true), (2, true), (3, true), (4, false), (5, false), (7, false), (9, true), (6, true), (0, false), (1, false), (6, false), (2, true), (2, true), (3, true), (3, true), (3, true), (4, false), (4, false), (5, false)]) 7 false ptree_21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_23 :
    checkCutNonHoles allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false)]) 12
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false)]) pcut_23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_25 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true)]) 8
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true)]) 1 true ptree_25 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_27 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true)]) 6
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true)]) 9 false ptree_27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_29 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, true), (0, true), (6, false)]) 6
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, true), (0, true), (6, false)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, true), (0, true), (6, false)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, true), (0, true), (6, false)]) 7 true ptree_29 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_31 :
    checkCutNonHoles allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, true), (0, true), (6, true)]) 6
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, true), (0, true), (6, true)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, true), (0, true), (6, true)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, true), (0, true), (6, true)]) pcut_31 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_33 :
    checkCutNonHoles allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false)]) 4
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false)]) pcut_33 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_35 :
    checkCutNonHoles allOrds_3857 faces_3857 rootBox 0 (mulMask 10 H3857 T3857) (initML H3857) (initML T3857) pcut_35 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3857
