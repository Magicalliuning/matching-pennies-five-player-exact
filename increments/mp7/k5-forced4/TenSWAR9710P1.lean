import TenSWAR9710Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9710

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_1 :
    checkCutNonHoles allOrds_9710 faces_9710 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, false), (4, false), (9, true), (0, false), (9, false), (1, false), (2, false), (4, false), (5, false), (8, true), (3, false)]) 18
      (walkP (mulMask 10 H9710 T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, false), (4, false), (9, true), (0, false), (9, false), (1, false), (2, false), (4, false), (5, false), (8, true), (3, false)])
      (walkML (initML H9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, false), (4, false), (9, true), (0, false), (9, false), (1, false), (2, false), (4, false), (5, false), (8, true), (3, false)])
      (walkML (initML T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, false), (4, false), (9, true), (0, false), (9, false), (1, false), (2, false), (4, false), (5, false), (8, true), (3, false)]) pcut_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_3 :
    checkChild allOrds_9710 faces_9710 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true), (9, true), (4, false), (1, false), (2, false), (4, false), (5, false), (8, false), (9, false), (1, false), (2, false), (4, false), (5, false), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (1, false), (2, false), (4, false), (5, false), (6, true), (7, true), (8, false)]) 33
      (walkP (mulMask 10 H9710 T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true), (9, true), (4, false), (1, false), (2, false), (4, false), (5, false), (8, false), (9, false), (1, false), (2, false), (4, false), (5, false), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (1, false), (2, false), (4, false), (5, false), (6, true), (7, true), (8, false)])
      (walkML (initML H9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true), (9, true), (4, false), (1, false), (2, false), (4, false), (5, false), (8, false), (9, false), (1, false), (2, false), (4, false), (5, false), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (1, false), (2, false), (4, false), (5, false), (6, true), (7, true), (8, false)])
      (walkML (initML T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true), (9, true), (4, false), (1, false), (2, false), (4, false), (5, false), (8, false), (9, false), (1, false), (2, false), (4, false), (5, false), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (1, false), (2, false), (4, false), (5, false), (6, true), (7, true), (8, false)]) 9 false ptree_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_5 :
    checkCutNonHoles allOrds_9710 faces_9710 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true), (9, true), (4, false), (1, false), (2, false), (4, false), (5, false), (8, false), (9, false), (1, false), (2, false)]) 18
      (walkP (mulMask 10 H9710 T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true), (9, true), (4, false), (1, false), (2, false), (4, false), (5, false), (8, false), (9, false), (1, false), (2, false)])
      (walkML (initML H9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true), (9, true), (4, false), (1, false), (2, false), (4, false), (5, false), (8, false), (9, false), (1, false), (2, false)])
      (walkML (initML T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true), (9, true), (4, false), (1, false), (2, false), (4, false), (5, false), (8, false), (9, false), (1, false), (2, false)]) pcut_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7 :
    checkChild allOrds_9710 faces_9710 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, true), (4, true), (8, false), (9, false), (1, false), (5, false), (8, false), (9, false), (2, false), (4, false)]) 16
      (walkP (mulMask 10 H9710 T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, true), (4, true), (8, false), (9, false), (1, false), (5, false), (8, false), (9, false), (2, false), (4, false)])
      (walkML (initML H9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, true), (4, true), (8, false), (9, false), (1, false), (5, false), (8, false), (9, false), (2, false), (4, false)])
      (walkML (initML T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, true), (4, true), (8, false), (9, false), (1, false), (5, false), (8, false), (9, false), (2, false), (4, false)]) 1 false ptree_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_9 :
    checkCutNonHoles allOrds_9710 faces_9710 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false)]) 7
      (walkP (mulMask 10 H9710 T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false)])
      (walkML (initML H9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false)])
      (walkML (initML T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false)]) pcut_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_11 :
    checkChild allOrds_9710 faces_9710 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (1, true), (5, true), (2, false), (4, false), (8, false), (9, false), (2, false), (4, false), (8, false), (9, false), (1, false), (5, false)]) 16
      (walkP (mulMask 10 H9710 T9710) [(0, true), (3, true), (6, true), (7, true), (1, true), (5, true), (2, false), (4, false), (8, false), (9, false), (2, false), (4, false), (8, false), (9, false), (1, false), (5, false)])
      (walkML (initML H9710) [(0, true), (3, true), (6, true), (7, true), (1, true), (5, true), (2, false), (4, false), (8, false), (9, false), (2, false), (4, false), (8, false), (9, false), (1, false), (5, false)])
      (walkML (initML T9710) [(0, true), (3, true), (6, true), (7, true), (1, true), (5, true), (2, false), (4, false), (8, false), (9, false), (2, false), (4, false), (8, false), (9, false), (1, false), (5, false)]) 2 false ptree_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_13 :
    checkCutNonHoles allOrds_9710 faces_9710 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (1, true)]) 5
      (walkP (mulMask 10 H9710 T9710) [(0, true), (3, true), (6, true), (7, true), (1, true)])
      (walkML (initML H9710) [(0, true), (3, true), (6, true), (7, true), (1, true)])
      (walkML (initML T9710) [(0, true), (3, true), (6, true), (7, true), (1, true)]) pcut_13 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9710
