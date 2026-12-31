import TenF3SWAR9463Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9463

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1 :
    checkChild allOrds_9463 faces_9463 (walkB rootBox [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true), (4, false), (8, false), (0, true), (9, true), (5, false), (3, true), (9, true), (2, true), (2, true), (2, true), (7, false)]) 28
      (walkP (mulMask 10 H9463 T9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true), (4, false), (8, false), (0, true), (9, true), (5, false), (3, true), (9, true), (2, true), (2, true), (2, true), (7, false)])
      (walkML (initML H9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true), (4, false), (8, false), (0, true), (9, true), (5, false), (3, true), (9, true), (2, true), (2, true), (2, true), (7, false)])
      (walkML (initML T9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true), (4, false), (8, false), (0, true), (9, true), (5, false), (3, true), (9, true), (2, true), (2, true), (2, true), (7, false)]) 0 true ptree_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_3 :
    checkChild allOrds_9463 faces_9463 (walkB rootBox [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true), (4, true), (5, false), (0, true), (9, true), (8, false), (3, true), (9, true)]) 24
      (walkP (mulMask 10 H9463 T9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true), (4, true), (5, false), (0, true), (9, true), (8, false), (3, true), (9, true)])
      (walkML (initML H9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true), (4, true), (5, false), (0, true), (9, true), (8, false), (3, true), (9, true)])
      (walkML (initML T9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true), (4, true), (5, false), (0, true), (9, true), (8, false), (3, true), (9, true)]) 2 false ptree_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_5 :
    checkCutNonHoles allOrds_9463 faces_9463 (walkB rootBox [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true)]) 17
      (walkP (mulMask 10 H9463 T9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true)])
      (walkML (initML H9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true)])
      (walkML (initML T9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true)]) pcut_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_7 :
    checkCutNonHoles allOrds_9463 faces_9463 (walkB rootBox [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false)]) 6
      (walkP (mulMask 10 H9463 T9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false)])
      (walkML (initML H9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false)])
      (walkML (initML T9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false)]) pcut_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9 :
    checkChild allOrds_9463 faces_9463 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (7, true), (3, true), (9, true), (5, true), (8, true), (1, true), (2, false), (7, true), (3, true), (9, true)]) 23
      (walkP (mulMask 10 H9463 T9463) [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (7, true), (3, true), (9, true), (5, true), (8, true), (1, true), (2, false), (7, true), (3, true), (9, true)])
      (walkML (initML H9463) [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (7, true), (3, true), (9, true), (5, true), (8, true), (1, true), (2, false), (7, true), (3, true), (9, true)])
      (walkML (initML T9463) [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (7, true), (3, true), (9, true), (5, true), (8, true), (1, true), (2, false), (7, true), (3, true), (9, true)]) 4 false ptree_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_11 :
    checkCutNonHoles allOrds_9463 faces_9463 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true), (0, false), (1, true), (4, false)]) 10
      (walkP (mulMask 10 H9463 T9463) [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true), (0, false), (1, true), (4, false)])
      (walkML (initML H9463) [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true), (0, false), (1, true), (4, false)])
      (walkML (initML T9463) [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true), (0, false), (1, true), (4, false)]) pcut_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_13 :
    checkCutNonHoles allOrds_9463 faces_9463 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true)]) 6
      (walkP (mulMask 10 H9463 T9463) [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true)])
      (walkML (initML H9463) [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true)])
      (walkML (initML T9463) [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true)]) pcut_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_15 :
    checkCutNonHoles allOrds_9463 faces_9463 (walkB rootBox [(0, true), (1, true), (6, true), (2, true), (9, true), (5, false), (3, true), (4, false), (8, false), (7, false), (4, true), (0, false), (1, true), (3, true), (6, true), (5, true), (8, true)]) 17
      (walkP (mulMask 10 H9463 T9463) [(0, true), (1, true), (6, true), (2, true), (9, true), (5, false), (3, true), (4, false), (8, false), (7, false), (4, true), (0, false), (1, true), (3, true), (6, true), (5, true), (8, true)])
      (walkML (initML H9463) [(0, true), (1, true), (6, true), (2, true), (9, true), (5, false), (3, true), (4, false), (8, false), (7, false), (4, true), (0, false), (1, true), (3, true), (6, true), (5, true), (8, true)])
      (walkML (initML T9463) [(0, true), (1, true), (6, true), (2, true), (9, true), (5, false), (3, true), (4, false), (8, false), (7, false), (4, true), (0, false), (1, true), (3, true), (6, true), (5, true), (8, true)]) pcut_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_17 :
    checkCutNonHoles allOrds_9463 faces_9463 (walkB rootBox [(0, true), (1, true), (6, true), (2, true)]) 4
      (walkP (mulMask 10 H9463 T9463) [(0, true), (1, true), (6, true), (2, true)])
      (walkML (initML H9463) [(0, true), (1, true), (6, true), (2, true)])
      (walkML (initML T9463) [(0, true), (1, true), (6, true), (2, true)]) pcut_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_19 :
    checkCutNonHoles allOrds_9463 faces_9463 rootBox 0 (mulMask 10 H9463 T9463) (initML H9463) (initML T9463) pcut_19 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9463
