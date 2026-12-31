import TenF3SWAR64Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR64

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (5, true)]) 24
      (walkP (mulMask 10 H64 T64) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (5, true)])
      (walkML (initML H64) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (5, true)])
      (walkML (initML T64) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (5, true)]) 0 false ptree_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_4 :
    checkCutNonHoles allOrds_64 faces_64 (walkB rootBox [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true)]) 8
      (walkP (mulMask 10 H64 T64) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true)])
      (walkML (initML H64) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true)])
      (walkML (initML T64) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true)]) pcut_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, true), (1, true), (3, true)]) 29
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, true), (1, true), (3, true)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, true), (1, true), (3, true)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, true), (1, true), (3, true)]) 6 false ptree_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_10 :
    checkCutNonHoles allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true), (4, false)]) 11
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true), (4, false)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true), (4, false)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true), (4, false)]) pcut_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_13 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (4, true), (6, true), (7, false), (5, false), (8, true), (3, true), (1, false), (2, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true)]) 22
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (4, true), (6, true), (7, false), (5, false), (8, true), (3, true), (1, false), (2, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (4, true), (6, true), (7, false), (5, false), (8, true), (3, true), (1, false), (2, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (4, true), (6, true), (7, false), (5, false), (8, true), (3, true), (1, false), (2, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true)]) 3 true ptree_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_16 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false)]) 6
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false)]) 4 false ptree_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_19 :
    checkCutNonHoles allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false), (1, false), (5, false), (7, true), (4, false), (6, false), (8, true), (9, false)]) 18
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false), (1, false), (5, false), (7, true), (4, false), (6, false), (8, true), (9, false)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false), (1, false), (5, false), (7, true), (4, false), (6, false), (8, true), (9, false)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false), (1, false), (5, false), (7, true), (4, false), (6, false), (8, true), (9, false)]) pcut_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_22 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false), (5, false), (8, true), (6, false), (0, false), (2, true), (9, false), (3, true), (5, false), (6, false), (1, false), (2, true), (3, true), (7, false), (8, true), (4, true), (0, false), (5, false), (6, false)]) 32
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false), (5, false), (8, true), (6, false), (0, false), (2, true), (9, false), (3, true), (5, false), (6, false), (1, false), (2, true), (3, true), (7, false), (8, true), (4, true), (0, false), (5, false), (6, false)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false), (5, false), (8, true), (6, false), (0, false), (2, true), (9, false), (3, true), (5, false), (6, false), (1, false), (2, true), (3, true), (7, false), (8, true), (4, true), (0, false), (5, false), (6, false)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false), (5, false), (8, true), (6, false), (0, false), (2, true), (9, false), (3, true), (5, false), (6, false), (1, false), (2, true), (3, true), (7, false), (8, true), (4, true), (0, false), (5, false), (6, false)]) 9 true ptree_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_25 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false), (5, false), (8, true), (6, false), (0, false), (2, true), (9, false), (3, true), (5, false), (6, false), (1, true), (3, true), (4, true), (0, false), (2, true), (5, false), (6, false), (7, false), (8, true)]) 32
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false), (5, false), (8, true), (6, false), (0, false), (2, true), (9, false), (3, true), (5, false), (6, false), (1, true), (3, true), (4, true), (0, false), (2, true), (5, false), (6, false), (7, false), (8, true)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false), (5, false), (8, true), (6, false), (0, false), (2, true), (9, false), (3, true), (5, false), (6, false), (1, true), (3, true), (4, true), (0, false), (2, true), (5, false), (6, false), (7, false), (8, true)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false), (5, false), (8, true), (6, false), (0, false), (2, true), (9, false), (3, true), (5, false), (6, false), (1, true), (3, true), (4, true), (0, false), (2, true), (5, false), (6, false), (7, false), (8, true)]) 9 false ptree_25 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_28 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true)]) 10
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true)]) 1 true ptree_28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_31 :
    checkCutNonHoles allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false)]) 6
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false)]) pcut_31 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_34 :
    checkCutNonHoles allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true)]) 2
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true)])
      (walkML (initML H64) [(0, false), (1, true)])
      (walkML (initML T64) [(0, false), (1, true)]) pcut_34 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_37 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false), (8, true), (0, false), (1, true), (1, true), (2, true), (2, true), (3, true), (3, true), (4, false), (5, false), (8, false), (1, true), (2, true)]) 45
      (walkP (mulMask 10 H64 T64) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false), (8, true), (0, false), (1, true), (1, true), (2, true), (2, true), (3, true), (3, true), (4, false), (5, false), (8, false), (1, true), (2, true)])
      (walkML (initML H64) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false), (8, true), (0, false), (1, true), (1, true), (2, true), (2, true), (3, true), (3, true), (4, false), (5, false), (8, false), (1, true), (2, true)])
      (walkML (initML T64) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false), (8, true), (0, false), (1, true), (1, true), (2, true), (2, true), (3, true), (3, true), (4, false), (5, false), (8, false), (1, true), (2, true)]) 3 true ptree_37 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_40 :
    checkCutNonHoles allOrds_64 faces_64 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false)]) 11
      (walkP (mulMask 10 H64 T64) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false)])
      (walkML (initML H64) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false)])
      (walkML (initML T64) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false)]) pcut_40 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR64
