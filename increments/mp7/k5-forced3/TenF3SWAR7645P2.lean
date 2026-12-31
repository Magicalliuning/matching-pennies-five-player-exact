import TenF3SWAR7645Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR7645

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_2 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true)]) 8
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true)])
      (walkML (initML H7645) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true)])
      (walkML (initML T7645) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true)]) 2 false ptree_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_5 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, true), (1, true), (2, true), (3, false), (3, false), (1, true), (2, true), (2, true), (0, true), (9, true), (0, false), (6, true), (6, true)]) 14
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, false), (1, true), (2, true), (2, true), (0, true), (9, true), (0, false), (6, true), (6, true)])
      (walkML (initML H7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, false), (1, true), (2, true), (2, true), (0, true), (9, true), (0, false), (6, true), (6, true)])
      (walkML (initML T7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, false), (1, true), (2, true), (2, true), (0, true), (9, true), (0, false), (6, true), (6, true)]) 9 true ptree_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, true), (1, true), (2, true), (3, false), (3, true), (1, true), (2, true)]) 8
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, true), (1, true), (2, true)])
      (walkML (initML H7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, true), (1, true), (2, true)])
      (walkML (initML T7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, true), (1, true), (2, true)]) 2 true ptree_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_11 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, true), (1, true), (2, true), (3, true), (3, false), (1, true), (2, true)]) 8
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, true), (1, true), (2, true), (3, true), (3, false), (1, true), (2, true)])
      (walkML (initML H7645) [(1, false), (3, true), (1, true), (2, true), (3, true), (3, false), (1, true), (2, true)])
      (walkML (initML T7645) [(1, false), (3, true), (1, true), (2, true), (3, true), (3, false), (1, true), (2, true)]) 2 true ptree_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_14 :
    checkCutNonHoles allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, true), (1, true), (2, true), (3, true), (3, true), (1, true)]) 7
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, true), (1, true), (2, true), (3, true), (3, true), (1, true)])
      (walkML (initML H7645) [(1, false), (3, true), (1, true), (2, true), (3, true), (3, true), (1, true)])
      (walkML (initML T7645) [(1, false), (3, true), (1, true), (2, true), (3, true), (3, true), (1, true)]) pcut_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_17 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false), (8, true), (0, true), (9, true), (3, true), (8, false), (8, false), (0, true), (9, true)]) 16
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false), (8, true), (0, true), (9, true), (3, true), (8, false), (8, false), (0, true), (9, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false), (8, true), (0, true), (9, true), (3, true), (8, false), (8, false), (0, true), (9, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false), (8, true), (0, true), (9, true), (3, true), (8, false), (8, false), (0, true), (9, true)]) 1 true ptree_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_20 :
    checkCutNonHoles allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false), (8, true), (0, true), (9, true), (3, true), (8, false), (8, true)]) 14
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false), (8, true), (0, true), (9, true), (3, true), (8, false), (8, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false), (8, true), (0, true), (9, true), (3, true), (8, false), (8, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false), (8, true), (0, true), (9, true), (3, true), (8, false), (8, true)]) pcut_20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_23 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, true), (1, false), (3, true)]) 10
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, true), (1, false), (3, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, true), (1, false), (3, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, true), (1, false), (3, true)]) 2 false ptree_23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_26 :
    checkCutNonHoles allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false)]) 8
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false)])
      (walkML (initML H7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false)])
      (walkML (initML T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false)]) pcut_26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_29 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true), (0, false), (9, false), (8, false), (4, true)]) 7
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true), (0, false), (9, false), (8, false), (4, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true), (0, false), (9, false), (8, false), (4, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true), (0, false), (9, false), (8, false), (4, true)]) 5 false ptree_29 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_32 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true), (0, false), (9, true), (6, true), (7, true)]) 7
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true), (0, false), (9, true), (6, true), (7, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true), (0, false), (9, true), (6, true), (7, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true), (0, false), (9, true), (6, true), (7, true)]) 0 true ptree_32 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_35 :
    checkCutNonHoles allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true), (0, false), (9, false)]) 5
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true), (0, false), (9, false)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true), (0, false), (9, false)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true), (0, false), (9, false)]) pcut_35 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_38 :
    checkCutNonHoles allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true), (6, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (7, false), (5, true)]) 16
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true), (6, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (7, false), (5, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true), (6, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (7, false), (5, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true), (6, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (7, false), (5, true)]) pcut_38 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_41 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true), (5, false), (7, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (6, false), (4, true), (8, false), (0, true), (7, true), (9, true), (1, false), (4, true), (6, false), (7, true), (2, true)]) 25
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true), (5, false), (7, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (6, false), (4, true), (8, false), (0, true), (7, true), (9, true), (1, false), (4, true), (6, false), (7, true), (2, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true), (5, false), (7, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (6, false), (4, true), (8, false), (0, true), (7, true), (9, true), (1, false), (4, true), (6, false), (7, true), (2, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true), (5, false), (7, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (6, false), (4, true), (8, false), (0, true), (7, true), (9, true), (1, false), (4, true), (6, false), (7, true), (2, true)]) 0 true ptree_41 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_44 :
    checkCutNonHoles allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true), (5, false), (7, true), (8, true)]) 9
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true), (5, false), (7, true), (8, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true), (5, false), (7, true), (8, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true), (5, false), (7, true), (8, true)]) pcut_44 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_47 :
    checkCutNonHoles allOrds_7645 faces_7645 (walkB rootBox [(1, true)]) 1
      (walkP (mulMask 10 H7645 T7645) [(1, true)])
      (walkML (initML H7645) [(1, true)])
      (walkML (initML T7645) [(1, true)]) pcut_47 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR7645
