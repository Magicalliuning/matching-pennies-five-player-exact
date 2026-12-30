import TenSWAR9710Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9710

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_9710 faces_9710 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, false), (4, false), (9, true), (0, false), (9, false), (1, false), (2, false), (4, false), (5, false), (8, true), (3, false), (1, false), (2, false), (4, false), (5, false), (6, true), (7, true), (0, true), (3, true), (1, false), (2, false), (4, false), (5, false), (6, true), (7, true), (8, true)]) 33
      (walkP (mulMask 10 H9710 T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, false), (4, false), (9, true), (0, false), (9, false), (1, false), (2, false), (4, false), (5, false), (8, true), (3, false), (1, false), (2, false), (4, false), (5, false), (6, true), (7, true), (0, true), (3, true), (1, false), (2, false), (4, false), (5, false), (6, true), (7, true), (8, true)])
      (walkML (initML H9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, false), (4, false), (9, true), (0, false), (9, false), (1, false), (2, false), (4, false), (5, false), (8, true), (3, false), (1, false), (2, false), (4, false), (5, false), (6, true), (7, true), (0, true), (3, true), (1, false), (2, false), (4, false), (5, false), (6, true), (7, true), (8, true)])
      (walkML (initML T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, false), (4, false), (9, true), (0, false), (9, false), (1, false), (2, false), (4, false), (5, false), (8, true), (3, false), (1, false), (2, false), (4, false), (5, false), (6, true), (7, true), (0, true), (3, true), (1, false), (2, false), (4, false), (5, false), (6, true), (7, true), (8, true)]) 9 true ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_2 :
    checkCutNonHoles allOrds_9710 faces_9710 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, false), (4, false)]) 9
      (walkP (mulMask 10 H9710 T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, false), (4, false)])
      (walkML (initML H9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, false), (4, false)])
      (walkML (initML T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, false), (4, false)]) pcut_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_4 :
    checkCutNonHoles allOrds_9710 faces_9710 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true), (9, true), (4, false), (1, false), (2, false), (4, false), (5, false), (8, false), (9, false), (1, false), (2, false), (4, false), (5, false), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (1, false), (2, false)]) 28
      (walkP (mulMask 10 H9710 T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true), (9, true), (4, false), (1, false), (2, false), (4, false), (5, false), (8, false), (9, false), (1, false), (2, false), (4, false), (5, false), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (1, false), (2, false)])
      (walkML (initML H9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true), (9, true), (4, false), (1, false), (2, false), (4, false), (5, false), (8, false), (9, false), (1, false), (2, false), (4, false), (5, false), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (1, false), (2, false)])
      (walkML (initML T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true), (9, true), (4, false), (1, false), (2, false), (4, false), (5, false), (8, false), (9, false), (1, false), (2, false), (4, false), (5, false), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (1, false), (2, false)]) pcut_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_6 :
    checkCutNonHoles allOrds_9710 faces_9710 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true), (9, true)]) 9
      (walkP (mulMask 10 H9710 T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true), (9, true)])
      (walkML (initML H9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true), (9, true)])
      (walkML (initML T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true), (9, true)]) pcut_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_8 :
    checkCutNonHoles allOrds_9710 faces_9710 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, true), (4, true)]) 8
      (walkP (mulMask 10 H9710 T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, true), (4, true)])
      (walkML (initML H9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, true), (4, true)])
      (walkML (initML T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, true), (4, true)]) pcut_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_10 :
    checkCutNonHoles allOrds_9710 faces_9710 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false)]) 6
      (walkP (mulMask 10 H9710 T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false)])
      (walkML (initML H9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false)])
      (walkML (initML T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false)]) pcut_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_12 :
    checkCutNonHoles allOrds_9710 faces_9710 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (1, true), (5, true)]) 6
      (walkP (mulMask 10 H9710 T9710) [(0, true), (3, true), (6, true), (7, true), (1, true), (5, true)])
      (walkML (initML H9710) [(0, true), (3, true), (6, true), (7, true), (1, true), (5, true)])
      (walkML (initML T9710) [(0, true), (3, true), (6, true), (7, true), (1, true), (5, true)]) pcut_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_14 :
    checkCutNonHoles allOrds_9710 faces_9710 rootBox 0 (mulMask 10 H9710 T9710) (initML H9710) (initML T9710) pcut_14 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9710
