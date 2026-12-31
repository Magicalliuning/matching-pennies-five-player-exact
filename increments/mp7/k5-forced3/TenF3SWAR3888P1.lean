import TenF3SWAR3888Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3888

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, false)]) 5
      (walkP (mulMask 10 H3888 T3888) [(0, false), (0, true), (1, true), (3, true), (0, false)])
      (walkML (initML H3888) [(0, false), (0, true), (1, true), (3, true), (0, false)])
      (walkML (initML T3888) [(0, false), (0, true), (1, true), (3, true), (0, false)]) 1 false ptree_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_4 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true)]) 9
      (walkP (mulMask 10 H3888 T3888) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true)])
      (walkML (initML H3888) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true)])
      (walkML (initML T3888) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true)]) 2 false ptree_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_7 :
    checkCutNonHoles allOrds_3888 faces_3888 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, false)]) 5
      (walkP (mulMask 10 H3888 T3888) [(0, false), (0, true), (1, true), (3, true), (0, false)])
      (walkML (initML H3888) [(0, false), (0, true), (1, true), (3, true), (0, false)])
      (walkML (initML T3888) [(0, false), (0, true), (1, true), (3, true), (0, false)]) pcut_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, false), (3, true), (7, true), (1, true)]) 5
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, false), (3, true), (7, true), (1, true)])
      (walkML (initML H3888) [(0, true), (1, false), (3, true), (7, true), (1, true)])
      (walkML (initML T3888) [(0, true), (1, false), (3, true), (7, true), (1, true)]) 1 true ptree_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_13 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, false), (9, false), (3, true), (6, false), (7, false), (0, true)]) 9
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, false), (9, false), (3, true), (6, false), (7, false), (0, true)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, false), (9, false), (3, true), (6, false), (7, false), (0, true)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, false), (9, false), (3, true), (6, false), (7, false), (0, true)]) 1 true ptree_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_16 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, false), (9, true), (8, true), (4, true), (7, true)]) 8
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, false), (9, true), (8, true), (4, true), (7, true)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, false), (9, true), (8, true), (4, true), (7, true)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, false), (9, true), (8, true), (4, true), (7, true)]) 7 true ptree_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_19 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false), (2, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, true), (2, true)]) 25
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false), (2, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, true), (2, true)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false), (2, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, true), (2, true)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false), (2, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, true), (2, true)]) 3 true ptree_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_22 :
    checkCutNonHoles allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true)]) 9
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true)]) pcut_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_25 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (9, false), (0, false), (5, false), (7, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, false), (2, true), (3, true), (4, true), (1, true), (5, false), (7, false), (8, false)]) 29
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (9, false), (0, false), (5, false), (7, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, false), (2, true), (3, true), (4, true), (1, true), (5, false), (7, false), (8, false)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (9, false), (0, false), (5, false), (7, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, false), (2, true), (3, true), (4, true), (1, true), (5, false), (7, false), (8, false)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (9, false), (0, false), (5, false), (7, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, false), (2, true), (3, true), (4, true), (1, true), (5, false), (7, false), (8, false)]) 9 false ptree_25 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_28 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (9, false), (0, false), (5, false), (7, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, false), (8, false), (9, false)]) 30
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (9, false), (0, false), (5, false), (7, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, false), (8, false), (9, false)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (9, false), (0, false), (5, false), (7, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, false), (8, false), (9, false)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (9, false), (0, false), (5, false), (7, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, false), (8, false), (9, false)]) 6 false ptree_28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_31 :
    checkCutNonHoles allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true)]) 8
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true)]) pcut_31 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_34 :
    checkCutNonHoles allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, false)]) 4
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, false)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, false)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, false)]) pcut_34 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_37 :
    checkCutNonHoles allOrds_3888 faces_3888 rootBox 0 (mulMask 10 H3888 T3888) (initML H3888) (initML T3888) pcut_37 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3888
