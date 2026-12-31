import TenF3SWAR3953Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3953

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_1 :
    checkCutNonHoles allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true), (3, true), (0, true)]) 9
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true), (3, true), (0, true)])
      (walkML (initML H3953) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true), (3, true), (0, true)])
      (walkML (initML T3953) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true), (3, true), (0, true)]) pcut_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_3 :
    checkChild allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true)]) 6
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true)])
      (walkML (initML H3953) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true)])
      (walkML (initML T3953) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true)]) 1 false ptree_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_5 :
    checkCutNonHoles allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, false), (3, false)]) 3
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, false), (3, false)])
      (walkML (initML H3953) [(0, true), (1, false), (3, false)])
      (walkML (initML T3953) [(0, true), (1, false), (3, false)]) pcut_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_7 :
    checkCutNonHoles allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, false), (2, true), (0, true), (1, false)]) 6
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, false), (2, true), (0, true), (1, false)])
      (walkML (initML H3953) [(0, true), (1, true), (3, false), (2, true), (0, true), (1, false)])
      (walkML (initML T3953) [(0, true), (1, true), (3, false), (2, true), (0, true), (1, false)]) pcut_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9 :
    checkChild allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, false), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, true), (7, false), (8, true), (9, true), (1, false), (2, true), (4, false), (7, false), (8, true), (9, true), (0, true)]) 26
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, false), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, true), (7, false), (8, true), (9, true), (1, false), (2, true), (4, false), (7, false), (8, true), (9, true), (0, true)])
      (walkML (initML H3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, false), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, true), (7, false), (8, true), (9, true), (1, false), (2, true), (4, false), (7, false), (8, true), (9, true), (0, true)])
      (walkML (initML T3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, false), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, true), (7, false), (8, true), (9, true), (1, false), (2, true), (4, false), (7, false), (8, true), (9, true), (0, true)]) 1 true ptree_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_11 :
    checkChild allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, false), (8, true), (9, true)]) 10
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, false), (8, true), (9, true)])
      (walkML (initML H3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, false), (8, true), (9, true)])
      (walkML (initML T3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, false), (8, true), (9, true)]) 0 true ptree_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_13 :
    checkChild allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, true), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, false), (7, false), (8, true), (9, true), (1, false), (2, true), (4, false), (7, false), (8, true), (9, true), (0, true), (1, true), (2, true), (3, true), (4, false), (5, false), (7, false), (8, true), (9, true)]) 34
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, true), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, false), (7, false), (8, true), (9, true), (1, false), (2, true), (4, false), (7, false), (8, true), (9, true), (0, true), (1, true), (2, true), (3, true), (4, false), (5, false), (7, false), (8, true), (9, true)])
      (walkML (initML H3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, true), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, false), (7, false), (8, true), (9, true), (1, false), (2, true), (4, false), (7, false), (8, true), (9, true), (0, true), (1, true), (2, true), (3, true), (4, false), (5, false), (7, false), (8, true), (9, true)])
      (walkML (initML T3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, true), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, false), (7, false), (8, true), (9, true), (1, false), (2, true), (4, false), (7, false), (8, true), (9, true), (0, true), (1, true), (2, true), (3, true), (4, false), (5, false), (7, false), (8, true), (9, true)]) 6 true ptree_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_15 :
    checkChild allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, true), (8, true), (9, true)]) 10
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, true), (8, true), (9, true)])
      (walkML (initML H3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, true), (8, true), (9, true)])
      (walkML (initML T3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, true), (8, true), (9, true)]) 0 true ptree_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_17 :
    checkCutNonHoles allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true)]) 5
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, true), (4, false), (6, true)])
      (walkML (initML H3953) [(0, true), (1, true), (3, true), (4, false), (6, true)])
      (walkML (initML T3953) [(0, true), (1, true), (3, true), (4, false), (6, true)]) pcut_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_19 :
    checkChild allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true), (2, true), (1, false), (2, true), (3, false), (0, true), (2, true)]) 12
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true), (2, true), (1, false), (2, true), (3, false), (0, true), (2, true)])
      (walkML (initML H3953) [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true), (2, true), (1, false), (2, true), (3, false), (0, true), (2, true)])
      (walkML (initML T3953) [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true), (2, true), (1, false), (2, true), (3, false), (0, true), (2, true)]) 1 false ptree_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_21 :
    checkCutNonHoles allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, true), (4, true), (6, false)]) 5
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, true), (4, true), (6, false)])
      (walkML (initML H3953) [(0, true), (1, true), (3, true), (4, true), (6, false)])
      (walkML (initML T3953) [(0, true), (1, true), (3, true), (4, true), (6, false)]) pcut_21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_23 :
    checkCutNonHoles allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, false)]) 3
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, false)])
      (walkML (initML H3953) [(0, true), (1, true), (3, false)])
      (walkML (initML T3953) [(0, true), (1, true), (3, false)]) pcut_23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_25 :
    checkCutNonHoles allOrds_3953 faces_3953 rootBox 0 (mulMask 10 H3953 T3953) (initML H3953) (initML T3953) pcut_25 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3953
