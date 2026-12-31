import TenF3SWAR0Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR0

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1 :
    checkChild allOrds_0 faces_0 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, false)]) 7
      (walkP (mulMask 10 H0 T0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, false)])
      (walkML (initML H0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, false)])
      (walkML (initML T0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, false)]) 8 false ptree_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_3 :
    checkChild allOrds_0 faces_0 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false)]) 21
      (walkP (mulMask 10 H0 T0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false)])
      (walkML (initML H0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false)])
      (walkML (initML T0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false)]) 4 false ptree_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_5 :
    checkCutNonHoles allOrds_0 faces_0 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true), (5, true), (8, true)]) 9
      (walkP (mulMask 10 H0 T0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true), (5, true), (8, true)])
      (walkML (initML H0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true), (5, true), (8, true)])
      (walkML (initML T0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true), (5, true), (8, true)]) pcut_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_7 :
    checkCutNonHoles allOrds_0 faces_0 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true)]) 6
      (walkP (mulMask 10 H0 T0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true)])
      (walkML (initML H0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true)])
      (walkML (initML T0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true)]) pcut_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_9 :
    checkCutNonHoles allOrds_0 faces_0 (walkB rootBox [(0, false), (1, true)]) 2
      (walkP (mulMask 10 H0 T0) [(0, false), (1, true)])
      (walkML (initML H0) [(0, false), (1, true)])
      (walkML (initML T0) [(0, false), (1, true)]) pcut_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_11 :
    checkChild allOrds_0 faces_0 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (9, false), (4, true), (2, true), (5, false), (0, false)]) 25
      (walkP (mulMask 10 H0 T0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (9, false), (4, true), (2, true), (5, false), (0, false)])
      (walkML (initML H0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (9, false), (4, true), (2, true), (5, false), (0, false)])
      (walkML (initML T0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (9, false), (4, true), (2, true), (5, false), (0, false)]) 1 true ptree_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_13 :
    checkChild allOrds_0 faces_0 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false)]) 30
      (walkP (mulMask 10 H0 T0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false)])
      (walkML (initML H0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false)])
      (walkML (initML T0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false)]) 8 false ptree_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_15 :
    checkCutNonHoles allOrds_0 faces_0 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false)]) 12
      (walkP (mulMask 10 H0 T0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false)])
      (walkML (initML H0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false)])
      (walkML (initML T0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false)]) pcut_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_17 :
    checkChild allOrds_0 faces_0 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false)]) 8
      (walkP (mulMask 10 H0 T0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false)])
      (walkML (initML H0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false)])
      (walkML (initML T0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false)]) 4 false ptree_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_19 :
    checkCutNonHoles allOrds_0 faces_0 (walkB rootBox [(0, true)]) 1
      (walkP (mulMask 10 H0 T0) [(0, true)])
      (walkML (initML H0) [(0, true)])
      (walkML (initML T0) [(0, true)]) pcut_19 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR0
