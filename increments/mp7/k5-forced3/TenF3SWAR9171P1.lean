import TenF3SWAR9171Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9171

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_1 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (5, false), (4, true), (1, true), (3, true), (6, true), (5, true), (8, true)]) 13
      (walkP (mulMask 10 H9171 T9171) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (5, false), (4, true), (1, true), (3, true), (6, true), (5, true), (8, true)])
      (walkML (initML H9171) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (5, false), (4, true), (1, true), (3, true), (6, true), (5, true), (8, true)])
      (walkML (initML T9171) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (5, false), (4, true), (1, true), (3, true), (6, true), (5, true), (8, true)]) pcut_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_5 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, false), (0, true), (1, true), (6, true), (4, true)]) 5
      (walkP (mulMask 10 H9171 T9171) [(0, false), (0, true), (1, true), (6, true), (4, true)])
      (walkML (initML H9171) [(0, false), (0, true), (1, true), (6, true), (4, true)])
      (walkML (initML T9171) [(0, false), (0, true), (1, true), (6, true), (4, true)]) pcut_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_9 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false)]) 6
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false)]) pcut_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_13 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, false), (7, true), (4, true), (3, false), (3, false), (5, true), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (5, true), (7, true)]) 26
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, false), (7, true), (4, true), (3, false), (3, false), (5, true), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (5, true), (7, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, false), (7, true), (4, true), (3, false), (3, false), (5, true), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (5, true), (7, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, false), (7, true), (4, true), (3, false), (3, false), (5, true), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (5, true), (7, true)]) 1 false ptree_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_17 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, false)]) 10
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, false)]) pcut_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_21 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, false)]) 8
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, false)]) 8 false ptree_21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_25 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false)]) 26
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false)]) pcut_25 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_29 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false)]) 26
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false)]) 2 true ptree_29 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_33 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, false), (0, false), (1, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true)]) 36
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, false), (0, false), (1, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, false), (0, false), (1, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, false), (0, false), (1, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true)]) 2 true ptree_33 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_37 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true)]) 25
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true)]) 2 true ptree_37 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_41 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true)]) 6
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true)]) 3 true ptree_41 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_45 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, false), (4, true), (3, false), (7, true), (3, false), (5, true), (7, true), (8, false), (9, true), (9, true), (1, false), (3, false), (4, true), (8, false), (9, true)]) 21
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, false), (4, true), (3, false), (7, true), (3, false), (5, true), (7, true), (8, false), (9, true), (9, true), (1, false), (3, false), (4, true), (8, false), (9, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, false), (4, true), (3, false), (7, true), (3, false), (5, true), (7, true), (8, false), (9, true), (9, true), (1, false), (3, false), (4, true), (8, false), (9, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, false), (4, true), (3, false), (7, true), (3, false), (5, true), (7, true), (8, false), (9, true), (9, true), (1, false), (3, false), (4, true), (8, false), (9, true)]) pcut_45 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_49 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, true), (6, true), (3, false), (4, true), (5, false), (7, true), (8, false), (9, true)]) 29
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, true), (6, true), (3, false), (4, true), (5, false), (7, true), (8, false), (9, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, true), (6, true), (3, false), (4, true), (5, false), (7, true), (8, false), (9, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, true), (6, true), (3, false), (4, true), (5, false), (7, true), (8, false), (9, true)]) 1 false ptree_49 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_53 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, true), (6, false), (0, false), (1, false)]) 8
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, false), (0, false), (1, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, false), (0, false), (1, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, false), (0, false), (1, false)]) 5 false ptree_53 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_57 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (5, true), (8, true), (1, true), (3, true), (7, true), (9, true)]) 19
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (5, true), (8, true), (1, true), (3, true), (7, true), (9, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (5, true), (8, true), (1, true), (3, true), (7, true), (9, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (5, true), (8, true), (1, true), (3, true), (7, true), (9, true)]) 4 true ptree_57 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_61 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false), (7, false), (5, false), (3, true), (9, true), (1, false), (4, true), (5, true), (7, true), (0, true), (4, true), (8, true), (9, true), (3, false)]) 21
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false), (7, false), (5, false), (3, true), (9, true), (1, false), (4, true), (5, true), (7, true), (0, true), (4, true), (8, true), (9, true), (3, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false), (7, false), (5, false), (3, true), (9, true), (1, false), (4, true), (5, true), (7, true), (0, true), (4, true), (8, true), (9, true), (3, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false), (7, false), (5, false), (3, true), (9, true), (1, false), (4, true), (5, true), (7, true), (0, true), (4, true), (8, true), (9, true), (3, false)]) 5 false ptree_61 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_65 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false)]) 8
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false)]) pcut_65 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_69 :
    checkCutNonHoles allOrds_9171 faces_9171 rootBox 0 (mulMask 10 H9171 T9171) (initML H9171) (initML T9171) pcut_69 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9171
