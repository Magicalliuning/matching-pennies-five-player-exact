import TenF3SWAR64Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR64

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (5, false), (0, false), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (7, false), (0, false), (0, false), (1, true), (2, true), (2, true), (3, true), (5, true), (7, true), (0, false), (4, true), (4, true), (4, true)]) 44
      (walkP (mulMask 10 H64 T64) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (5, false), (0, false), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (7, false), (0, false), (0, false), (1, true), (2, true), (2, true), (3, true), (5, true), (7, true), (0, false), (4, true), (4, true), (4, true)])
      (walkML (initML H64) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (5, false), (0, false), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (7, false), (0, false), (0, false), (1, true), (2, true), (2, true), (3, true), (5, true), (7, true), (0, false), (4, true), (4, true), (4, true)])
      (walkML (initML T64) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (5, false), (0, false), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (7, false), (0, false), (0, false), (1, true), (2, true), (2, true), (3, true), (5, true), (7, true), (0, false), (4, true), (4, true), (4, true)]) 6 true ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_3 :
    checkCutNonHoles allOrds_64 faces_64 (walkB rootBox [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (5, true), (7, true)]) 16
      (walkP (mulMask 10 H64 T64) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (5, true), (7, true)])
      (walkML (initML H64) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (5, true), (7, true)])
      (walkML (initML T64) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (5, true), (7, true)]) pcut_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_6 :
    checkCutNonHoles allOrds_64 faces_64 (walkB rootBox [(0, false), (1, false), (7, false), (3, false)]) 4
      (walkP (mulMask 10 H64 T64) [(0, false), (1, false), (7, false), (3, false)])
      (walkML (initML H64) [(0, false), (1, false), (7, false), (3, false)])
      (walkML (initML T64) [(0, false), (1, false), (7, false), (3, false)]) pcut_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_9 :
    checkCutNonHoles allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false)]) 18
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false)]) pcut_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_12 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (4, true), (6, true), (7, false), (5, false), (8, true), (3, true), (1, false), (2, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false)]) 23
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (4, true), (6, true), (7, false), (5, false), (8, true), (3, true), (1, false), (2, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (4, true), (6, true), (7, false), (5, false), (8, true), (3, true), (1, false), (2, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (4, true), (6, true), (7, false), (5, false), (8, true), (3, true), (1, false), (2, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false)]) 5 false ptree_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_15 :
    checkCutNonHoles allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (4, true), (6, true), (7, false), (5, false)]) 10
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (4, true), (6, true), (7, false), (5, false)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (4, true), (6, true), (7, false), (5, false)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (4, true), (6, true), (7, false), (5, false)]) pcut_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_18 :
    checkCutNonHoles allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false), (1, false), (5, false), (7, true), (4, false), (6, false), (8, true), (9, false), (0, false), (2, true), (3, true), (5, false), (6, false), (1, true)]) 24
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false), (1, false), (5, false), (7, true), (4, false), (6, false), (8, true), (9, false), (0, false), (2, true), (3, true), (5, false), (6, false), (1, true)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false), (1, false), (5, false), (7, true), (4, false), (6, false), (8, true), (9, false), (0, false), (2, true), (3, true), (5, false), (6, false), (1, true)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false), (1, false), (5, false), (7, true), (4, false), (6, false), (8, true), (9, false), (0, false), (2, true), (3, true), (5, false), (6, false), (1, true)]) pcut_18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_21 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true)]) 9
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true)]) 4 false ptree_21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_24 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false), (5, false), (8, true), (6, false), (0, false), (2, true), (9, false), (3, true), (5, false), (6, false), (1, true), (3, true), (4, true), (0, false), (2, true), (5, false), (6, false), (7, false), (8, true), (9, true), (0, false), (0, false), (1, false), (4, false), (9, false), (2, true), (2, true), (2, true), (3, true), (3, true), (3, true)]) 44
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false), (5, false), (8, true), (6, false), (0, false), (2, true), (9, false), (3, true), (5, false), (6, false), (1, true), (3, true), (4, true), (0, false), (2, true), (5, false), (6, false), (7, false), (8, true), (9, true), (0, false), (0, false), (1, false), (4, false), (9, false), (2, true), (2, true), (2, true), (3, true), (3, true), (3, true)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false), (5, false), (8, true), (6, false), (0, false), (2, true), (9, false), (3, true), (5, false), (6, false), (1, true), (3, true), (4, true), (0, false), (2, true), (5, false), (6, false), (7, false), (8, true), (9, true), (0, false), (0, false), (1, false), (4, false), (9, false), (2, true), (2, true), (2, true), (3, true), (3, true), (3, true)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false), (5, false), (8, true), (6, false), (0, false), (2, true), (9, false), (3, true), (5, false), (6, false), (1, true), (3, true), (4, true), (0, false), (2, true), (5, false), (6, false), (7, false), (8, true), (9, true), (0, false), (0, false), (1, false), (4, false), (9, false), (2, true), (2, true), (2, true), (3, true), (3, true), (3, true)]) 5 false ptree_24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_27 :
    checkCutNonHoles allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false)]) 14
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false)]) pcut_27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_30 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, true), (8, true)]) 8
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, true), (8, true)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, true), (8, true)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, true), (8, true)]) 7 false ptree_30 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_33 :
    checkCutNonHoles allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, false)]) 4
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, false)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, false)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, false)]) pcut_33 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_36 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, false), (0, false)]) 27
      (walkP (mulMask 10 H64 T64) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, false), (0, false)])
      (walkML (initML H64) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, false), (0, false)])
      (walkML (initML T64) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, false), (0, false)]) 1 true ptree_36 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_39 :
    checkCutNonHoles allOrds_64 faces_64 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false)]) 18
      (walkP (mulMask 10 H64 T64) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false)])
      (walkML (initML H64) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false)])
      (walkML (initML T64) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false)]) pcut_39 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_42 :
    checkCutNonHoles allOrds_64 faces_64 rootBox 0 (mulMask 10 H64 T64) (initML H64) (initML T64) pcut_42 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR64
