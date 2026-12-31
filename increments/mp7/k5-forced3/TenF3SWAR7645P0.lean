import TenF3SWAR7645Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR7645

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true), (0, true), (9, true), (0, true), (9, true)]) 13
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true), (0, true), (9, true), (0, true), (9, true)])
      (walkML (initML H7645) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true), (0, true), (9, true), (0, true), (9, true)])
      (walkML (initML T7645) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true), (0, true), (9, true), (0, true), (9, true)]) 0 true ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_3 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true)]) 7
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true)])
      (walkML (initML H7645) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true)])
      (walkML (initML T7645) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true)]) 3 false ptree_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_6 :
    checkCutNonHoles allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, true), (1, true), (2, true), (3, false), (3, false), (1, true), (2, true), (2, true), (0, true)]) 10
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, false), (1, true), (2, true), (2, true), (0, true)])
      (walkML (initML H7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, false), (1, true), (2, true), (2, true), (0, true)])
      (walkML (initML T7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, false), (1, true), (2, true), (2, true), (0, true)]) pcut_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_9 :
    checkCutNonHoles allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, true), (1, true), (2, true), (3, false), (3, true), (1, true)]) 7
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, true), (1, true)])
      (walkML (initML H7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, true), (1, true)])
      (walkML (initML T7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, true), (1, true)]) pcut_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_12 :
    checkCutNonHoles allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, true), (1, true), (2, true), (3, true), (3, false), (1, true)]) 7
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, true), (1, true), (2, true), (3, true), (3, false), (1, true)])
      (walkML (initML H7645) [(1, false), (3, true), (1, true), (2, true), (3, true), (3, false), (1, true)])
      (walkML (initML T7645) [(1, false), (3, true), (1, true), (2, true), (3, true), (3, false), (1, true)]) pcut_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_15 :
    checkCutNonHoles allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, true), (1, true), (2, true)]) 4
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, true), (1, true), (2, true)])
      (walkML (initML H7645) [(1, false), (3, true), (1, true), (2, true)])
      (walkML (initML T7645) [(1, false), (3, true), (1, true), (2, true)]) pcut_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_18 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false), (8, true), (0, true), (9, true), (3, true), (8, false), (8, true), (0, true), (9, true), (4, false), (5, true), (6, true), (5, true), (6, true)]) 21
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false), (8, true), (0, true), (9, true), (3, true), (8, false), (8, true), (0, true), (9, true), (4, false), (5, true), (6, true), (5, true), (6, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false), (8, true), (0, true), (9, true), (3, true), (8, false), (8, true), (0, true), (9, true), (4, false), (5, true), (6, true), (5, true), (6, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false), (8, true), (0, true), (9, true), (3, true), (8, false), (8, true), (0, true), (9, true), (4, false), (5, true), (6, true), (5, true), (6, true)]) 7 false ptree_18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_21 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false), (8, true), (0, true), (9, true), (3, true)]) 12
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false), (8, true), (0, true), (9, true), (3, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false), (8, true), (0, true), (9, true), (3, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false), (8, true), (0, true), (9, true), (3, true)]) 8 true ptree_21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_24 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, true), (1, true), (0, true), (9, true)]) 11
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, true), (1, true), (0, true), (9, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, true), (1, true), (0, true), (9, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, true), (1, true), (0, true), (9, true)]) 0 false ptree_24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_27 :
    checkCutNonHoles allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false)]) 7
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false)])
      (walkML (initML H7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false)])
      (walkML (initML T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false)]) pcut_27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_30 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true), (0, false), (9, false), (8, false)]) 6
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true), (0, false), (9, false), (8, false)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true), (0, false), (9, false), (8, false)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true), (0, false), (9, false), (8, false)]) 4 false ptree_30 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_33 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true), (0, false), (9, true), (6, true)]) 6
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true), (0, false), (9, true), (6, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true), (0, false), (9, true), (6, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true), (0, false), (9, true), (6, true)]) 7 false ptree_33 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_36 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true), (6, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (7, false), (5, true), (8, false), (0, true), (6, true), (9, true), (1, false), (4, false), (5, true), (6, true), (2, true)]) 25
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true), (6, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (7, false), (5, true), (8, false), (0, true), (6, true), (9, true), (1, false), (4, false), (5, true), (6, true), (2, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true), (6, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (7, false), (5, true), (8, false), (0, true), (6, true), (9, true), (1, false), (4, false), (5, true), (6, true), (2, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true), (6, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (7, false), (5, true), (8, false), (0, true), (6, true), (9, true), (1, false), (4, false), (5, true), (6, true), (2, true)]) 0 true ptree_36 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_39 :
    checkCutNonHoles allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true), (6, true), (8, true)]) 9
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true), (6, true), (8, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true), (6, true), (8, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true), (6, true), (8, true)]) pcut_39 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_42 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true), (5, false), (7, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (6, false), (4, true), (8, false), (0, true), (7, true), (9, true), (1, true), (2, true), (0, true), (3, false), (4, true), (5, false), (6, false), (7, true), (9, true)]) 29
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true), (5, false), (7, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (6, false), (4, true), (8, false), (0, true), (7, true), (9, true), (1, true), (2, true), (0, true), (3, false), (4, true), (5, false), (6, false), (7, true), (9, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true), (5, false), (7, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (6, false), (4, true), (8, false), (0, true), (7, true), (9, true), (1, true), (2, true), (0, true), (3, false), (4, true), (5, false), (6, false), (7, true), (9, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true), (5, false), (7, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (6, false), (4, true), (8, false), (0, true), (7, true), (9, true), (1, true), (2, true), (0, true), (3, false), (4, true), (5, false), (6, false), (7, true), (9, true)]) 8 true ptree_42 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_45 :
    checkCutNonHoles allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true)]) 6
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true)]) pcut_45 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_48 :
    checkCutNonHoles allOrds_7645 faces_7645 rootBox 0 (mulMask 10 H7645 T7645) (initML H7645) (initML T7645) pcut_48 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR7645
