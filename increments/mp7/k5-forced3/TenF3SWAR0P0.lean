import TenF3SWAR0Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR0

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_0 faces_0 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (3, true), (0, false)]) 6
      (walkP (mulMask 10 H0 T0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, false)])
      (walkML (initML H0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, false)])
      (walkML (initML T0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, false)]) 6 true ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_2 :
    checkChild allOrds_0 faces_0 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true)]) 23
      (walkP (mulMask 10 H0 T0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true)])
      (walkML (initML H0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true)])
      (walkML (initML T0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true)]) 5 true ptree_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_4 :
    checkCutNonHoles allOrds_0 faces_0 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false)]) 14
      (walkP (mulMask 10 H0 T0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false)])
      (walkML (initML H0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false)])
      (walkML (initML T0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false)]) pcut_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_6 :
    checkChild allOrds_0 faces_0 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true)]) 7
      (walkP (mulMask 10 H0 T0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true)])
      (walkML (initML H0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true)])
      (walkML (initML T0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true)]) 5 false ptree_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8 :
    checkChild allOrds_0 faces_0 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (6, true), (3, true), (7, true)]) 7
      (walkP (mulMask 10 H0 T0) [(0, false), (1, true), (2, true), (9, true), (6, true), (3, true), (7, true)])
      (walkML (initML H0) [(0, false), (1, true), (2, true), (9, true), (6, true), (3, true), (7, true)])
      (walkML (initML T0) [(0, false), (1, true), (2, true), (9, true), (6, true), (3, true), (7, true)]) 0 false ptree_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10 :
    checkChild allOrds_0 faces_0 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (9, false), (4, false), (1, true), (2, true), (3, true), (6, false)]) 26
      (walkP (mulMask 10 H0 T0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (9, false), (4, false), (1, true), (2, true), (3, true), (6, false)])
      (walkML (initML H0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (9, false), (4, false), (1, true), (2, true), (3, true), (6, false)])
      (walkML (initML T0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (9, false), (4, false), (1, true), (2, true), (3, true), (6, false)]) 5 true ptree_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_12 :
    checkChild allOrds_0 faces_0 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false), (8, true), (0, false), (1, true), (1, true), (2, true), (2, true), (3, true), (3, true), (4, false), (5, false), (8, false), (1, true), (2, true), (3, true), (6, false), (6, false), (6, false)]) 47
      (walkP (mulMask 10 H0 T0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false), (8, true), (0, false), (1, true), (1, true), (2, true), (2, true), (3, true), (3, true), (4, false), (5, false), (8, false), (1, true), (2, true), (3, true), (6, false), (6, false), (6, false)])
      (walkML (initML H0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false), (8, true), (0, false), (1, true), (1, true), (2, true), (2, true), (3, true), (3, true), (4, false), (5, false), (8, false), (1, true), (2, true), (3, true), (6, false), (6, false), (6, false)])
      (walkML (initML T0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false), (8, true), (0, false), (1, true), (1, true), (2, true), (2, true), (3, true), (3, true), (4, false), (5, false), (8, false), (1, true), (2, true), (3, true), (6, false), (6, false), (6, false)]) 7 false ptree_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_14 :
    checkCutNonHoles allOrds_0 faces_0 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false)]) 18
      (walkP (mulMask 10 H0 T0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false)])
      (walkML (initML H0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false)])
      (walkML (initML T0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false)]) pcut_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_16 :
    checkCutNonHoles allOrds_0 faces_0 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true)]) 10
      (walkP (mulMask 10 H0 T0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true)])
      (walkML (initML H0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true)])
      (walkML (initML T0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true)]) pcut_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_18 :
    checkCutNonHoles allOrds_0 faces_0 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true)]) 6
      (walkP (mulMask 10 H0 T0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true)])
      (walkML (initML H0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true)])
      (walkML (initML T0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true)]) pcut_18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_20 :
    checkCutNonHoles allOrds_0 faces_0 rootBox 0 (mulMask 10 H0 T0) (initML H0) (initML T0) pcut_20 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR0
