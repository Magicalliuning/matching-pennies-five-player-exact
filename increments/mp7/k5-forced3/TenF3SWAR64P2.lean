import TenF3SWAR64Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR64

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_2 :
    checkCutNonHoles allOrds_64 faces_64 (walkB rootBox [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false)]) 23
      (walkP (mulMask 10 H64 T64) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false)])
      (walkML (initML H64) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false)])
      (walkML (initML T64) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false)]) pcut_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_5 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, false), (7, false), (3, true)]) 4
      (walkP (mulMask 10 H64 T64) [(0, false), (1, false), (7, false), (3, true)])
      (walkML (initML H64) [(0, false), (1, false), (7, false), (3, true)])
      (walkML (initML T64) [(0, false), (1, false), (7, false), (3, true)]) 6 false ptree_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_8 :
    checkCutNonHoles allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true)]) 24
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true)]) pcut_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_11 :
    checkCutNonHoles allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true)]) 8
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true)]) pcut_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_14 :
    checkCutNonHoles allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (4, true), (6, true), (7, false), (5, false), (8, true), (3, true), (1, false), (2, true), (9, true), (5, true)]) 16
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (4, true), (6, true), (7, false), (5, false), (8, true), (3, true), (1, false), (2, true), (9, true), (5, true)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (4, true), (6, true), (7, false), (5, false), (8, true), (3, true), (1, false), (2, true), (9, true), (5, true)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (4, true), (6, true), (7, false), (5, false), (8, true), (3, true), (1, false), (2, true), (9, true), (5, true)]) pcut_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_17 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false), (1, false), (5, false), (7, true), (4, false), (6, false), (8, true), (9, false), (0, false), (2, true), (3, true), (5, false), (6, false), (1, true), (3, true), (4, true), (0, false), (2, true), (5, false), (6, false), (7, true)]) 31
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false), (1, false), (5, false), (7, true), (4, false), (6, false), (8, true), (9, false), (0, false), (2, true), (3, true), (5, false), (6, false), (1, true), (3, true), (4, true), (0, false), (2, true), (5, false), (6, false), (7, true)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false), (1, false), (5, false), (7, true), (4, false), (6, false), (8, true), (9, false), (0, false), (2, true), (3, true), (5, false), (6, false), (1, true), (3, true), (4, true), (0, false), (2, true), (5, false), (6, false), (7, true)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false), (1, false), (5, false), (7, true), (4, false), (6, false), (8, true), (9, false), (0, false), (2, true), (3, true), (5, false), (6, false), (1, true), (3, true), (4, true), (0, false), (2, true), (5, false), (6, false), (7, true)]) 8 true ptree_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_20 :
    checkCutNonHoles allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false), (1, false)]) 12
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false), (1, false)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false), (1, false)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false), (1, false)]) pcut_20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_23 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false), (5, false), (8, true), (6, false), (0, false), (2, true), (9, false), (3, true), (5, false), (6, false), (1, true), (3, true), (4, false), (0, false), (2, true), (5, false), (6, false), (7, false), (8, true)]) 32
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false), (5, false), (8, true), (6, false), (0, false), (2, true), (9, false), (3, true), (5, false), (6, false), (1, true), (3, true), (4, false), (0, false), (2, true), (5, false), (6, false), (7, false), (8, true)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false), (5, false), (8, true), (6, false), (0, false), (2, true), (9, false), (3, true), (5, false), (6, false), (1, true), (3, true), (4, false), (0, false), (2, true), (5, false), (6, false), (7, false), (8, true)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false), (5, false), (8, true), (6, false), (0, false), (2, true), (9, false), (3, true), (5, false), (6, false), (1, true), (3, true), (4, false), (0, false), (2, true), (5, false), (6, false), (7, false), (8, true)]) 9 true ptree_23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_26 :
    checkCutNonHoles allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false), (5, false), (8, true), (6, false), (0, false), (2, true), (9, false), (3, true), (5, false), (6, false), (1, true)]) 24
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false), (5, false), (8, true), (6, false), (0, false), (2, true), (9, false), (3, true), (5, false), (6, false), (1, true)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false), (5, false), (8, true), (6, false), (0, false), (2, true), (9, false), (3, true), (5, false), (6, false), (1, true)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false), (5, false), (8, true), (6, false), (0, false), (2, true), (9, false), (3, true), (5, false), (6, false), (1, true)]) pcut_26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_29 :
    checkCutNonHoles allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true)]) 8
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true)]) pcut_29 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_32 :
    checkCutNonHoles allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false)]) 5
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false)]) pcut_32 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_35 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, false), (0, false), (1, true), (2, true), (3, true)]) 28
      (walkP (mulMask 10 H64 T64) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, false), (0, false), (1, true), (2, true), (3, true)])
      (walkML (initML H64) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, false), (0, false), (1, true), (2, true), (3, true)])
      (walkML (initML T64) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, false), (0, false), (1, true), (2, true), (3, true)]) 5 true ptree_35 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_38 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false)]) 32
      (walkP (mulMask 10 H64 T64) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false)])
      (walkML (initML H64) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false)])
      (walkML (initML T64) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false)]) 8 false ptree_38 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_41 :
    checkCutNonHoles allOrds_64 faces_64 (walkB rootBox [(0, true)]) 1
      (walkP (mulMask 10 H64 T64) [(0, true)])
      (walkML (initML H64) [(0, true)])
      (walkML (initML T64) [(0, true)]) pcut_41 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR64
