import TenF3SWAR7645Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR7645

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_1 :
    checkCutNonHoles allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true), (0, true), (9, true), (0, true)]) 12
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true), (0, true), (9, true), (0, true)])
      (walkML (initML H7645) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true), (0, true), (9, true), (0, true)])
      (walkML (initML T7645) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true), (0, true), (9, true), (0, true)]) pcut_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_4 :
    checkCutNonHoles allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true)]) 7
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true)])
      (walkML (initML H7645) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true)])
      (walkML (initML T7645) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true)]) pcut_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_7 :
    checkCutNonHoles allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, true), (1, true), (2, true), (3, false), (3, false), (1, true), (2, true)]) 8
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, false), (1, true), (2, true)])
      (walkML (initML H7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, false), (1, true), (2, true)])
      (walkML (initML T7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, false), (1, true), (2, true)]) pcut_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_10 :
    checkCutNonHoles allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, true), (1, true), (2, true), (3, false), (3, false)]) 6
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, false)])
      (walkML (initML H7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, false)])
      (walkML (initML T7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, false)]) pcut_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_13 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, true), (1, true), (2, true), (3, true), (3, true), (1, true), (2, true)]) 8
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, true), (1, true), (2, true), (3, true), (3, true), (1, true), (2, true)])
      (walkML (initML H7645) [(1, false), (3, true), (1, true), (2, true), (3, true), (3, true), (1, true), (2, true)])
      (walkML (initML T7645) [(1, false), (3, true), (1, true), (2, true), (3, true), (3, true), (1, true), (2, true)]) 2 true ptree_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_16 :
    checkCutNonHoles allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, false)]) 2
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, false)])
      (walkML (initML H7645) [(1, false), (3, false)])
      (walkML (initML T7645) [(1, false), (3, false)]) pcut_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_19 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false), (8, true), (0, true), (9, true), (3, true), (8, false), (8, true), (0, true), (9, true), (4, true), (7, true), (4, true), (5, false), (6, false), (7, true)]) 22
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false), (8, true), (0, true), (9, true), (3, true), (8, false), (8, true), (0, true), (9, true), (4, true), (7, true), (4, true), (5, false), (6, false), (7, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false), (8, true), (0, true), (9, true), (3, true), (8, false), (8, true), (0, true), (9, true), (4, true), (7, true), (4, true), (5, false), (6, false), (7, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false), (8, true), (0, true), (9, true), (3, true), (8, false), (8, true), (0, true), (9, true), (4, true), (7, true), (4, true), (5, false), (6, false), (7, true)]) 1 false ptree_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_22 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, true), (1, false), (3, true), (2, true)]) 11
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, true), (1, false), (3, true), (2, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, true), (1, false), (3, true), (2, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, true), (1, false), (3, true), (2, true)]) 0 true ptree_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_25 :
    checkCutNonHoles allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, true), (1, true)]) 9
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, true), (1, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, true), (1, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, true), (1, true)]) pcut_25 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_28 :
    checkCutNonHoles allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, false), (3, true)]) 4
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, false), (3, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, false), (3, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, false), (3, true)]) pcut_28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_31 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true), (0, false), (9, false), (8, true)]) 6
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true), (0, false), (9, false), (8, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true), (0, false), (9, false), (8, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true), (0, false), (9, false), (8, true)]) 0 true ptree_31 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_34 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true), (0, false), (9, true)]) 5
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true), (0, false), (9, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true), (0, false), (9, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true), (0, false), (9, true)]) 6 false ptree_34 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_37 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true), (6, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (7, false), (5, true), (8, false), (0, true), (6, true), (9, true), (1, true), (2, true), (0, true), (3, false), (4, false), (5, true), (6, true), (7, false), (9, true)]) 29
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true), (6, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (7, false), (5, true), (8, false), (0, true), (6, true), (9, true), (1, true), (2, true), (0, true), (3, false), (4, false), (5, true), (6, true), (7, false), (9, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true), (6, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (7, false), (5, true), (8, false), (0, true), (6, true), (9, true), (1, true), (2, true), (0, true), (3, false), (4, false), (5, true), (6, true), (7, false), (9, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true), (6, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (7, false), (5, true), (8, false), (0, true), (6, true), (9, true), (1, true), (2, true), (0, true), (3, false), (4, false), (5, true), (6, true), (7, false), (9, true)]) 8 true ptree_37 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_40 :
    checkCutNonHoles allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true)]) 7
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true)]) pcut_40 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_43 :
    checkCutNonHoles allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true), (5, false), (7, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (6, false), (4, true), (8, false)]) 17
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true), (5, false), (7, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (6, false), (4, true), (8, false)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true), (5, false), (7, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (6, false), (4, true), (8, false)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true), (5, false), (7, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (6, false), (4, true), (8, false)]) pcut_43 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_46 :
    checkCutNonHoles allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true), (0, false)]) 4
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true), (0, false)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true), (0, false)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true), (0, false)]) pcut_46 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR7645
