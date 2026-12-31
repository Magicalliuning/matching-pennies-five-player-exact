import TenF3SWAR7656Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR7656

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_1 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true), (0, true), (0, true)]) 11
      (walkP (mulMask 10 H7656 T7656) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true), (0, true), (0, true)])
      (walkML (initML H7656) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true), (0, true), (0, true)])
      (walkML (initML T7656) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true), (0, true), (0, true)]) pcut_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_6 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, false), (3, false)]) 2
      (walkP (mulMask 10 H7656 T7656) [(1, false), (3, false)])
      (walkML (initML H7656) [(1, false), (3, false)])
      (walkML (initML T7656) [(1, false), (3, false)]) pcut_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_11 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, false), (5, true), (9, true), (9, true), (2, false), (1, false), (0, true), (5, true), (6, true), (6, true), (7, false)]) 21
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, false), (5, true), (9, true), (9, true), (2, false), (1, false), (0, true), (5, true), (6, true), (6, true), (7, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, false), (5, true), (9, true), (9, true), (2, false), (1, false), (0, true), (5, true), (6, true), (6, true), (7, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, false), (5, true), (9, true), (9, true), (2, false), (1, false), (0, true), (5, true), (6, true), (6, true), (7, false)]) 9 true ptree_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_16 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true), (5, true)]) 12
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true), (5, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true), (5, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true), (5, true)]) pcut_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_21 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, true)]) 8
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, true)]) 8 true ptree_21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_26 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, false)]) 8
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, false)]) 8 false ptree_26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_31 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true)]) 8
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true)]) 8 false ptree_31 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_36 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, false), (9, false)]) 5
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, false), (9, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, false), (9, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, false), (9, false)]) pcut_36 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_41 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (8, false), (6, false), (7, false), (9, false), (4, true), (2, true), (5, false), (0, false), (1, true), (3, true)]) 27
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (8, false), (6, false), (7, false), (9, false), (4, true), (2, true), (5, false), (0, false), (1, true), (3, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (8, false), (6, false), (7, false), (9, false), (4, true), (2, true), (5, false), (0, false), (1, true), (3, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (8, false), (6, false), (7, false), (9, false), (4, true), (2, true), (5, false), (0, false), (1, true), (3, true)]) 6 false ptree_41 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_46 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true)]) 11
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true)]) pcut_46 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_51 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, false), (5, true), (3, false), (6, true), (9, true), (9, true), (8, false), (0, true), (5, true), (6, true), (7, false), (9, true), (1, false), (4, false), (5, true), (6, true), (2, true), (0, true), (3, false), (7, false), (9, true)]) 29
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, false), (5, true), (3, false), (6, true), (9, true), (9, true), (8, false), (0, true), (5, true), (6, true), (7, false), (9, true), (1, false), (4, false), (5, true), (6, true), (2, true), (0, true), (3, false), (7, false), (9, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, false), (5, true), (3, false), (6, true), (9, true), (9, true), (8, false), (0, true), (5, true), (6, true), (7, false), (9, true), (1, false), (4, false), (5, true), (6, true), (2, true), (0, true), (3, false), (7, false), (9, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, false), (5, true), (3, false), (6, true), (9, true), (9, true), (8, false), (0, true), (5, true), (6, true), (7, false), (9, true), (1, false), (4, false), (5, true), (6, true), (2, true), (0, true), (3, false), (7, false), (9, true)]) 8 true ptree_51 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_56 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, false), (3, false), (7, true), (9, true), (9, true), (8, false), (0, true), (4, true), (6, false), (7, true), (9, true)]) 20
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, false), (3, false), (7, true), (9, true), (9, true), (8, false), (0, true), (4, true), (6, false), (7, true), (9, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, false), (3, false), (7, true), (9, true), (9, true), (8, false), (0, true), (4, true), (6, false), (7, true), (9, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, false), (3, false), (7, true), (9, true), (9, true), (8, false), (0, true), (4, true), (6, false), (7, true), (9, true)]) pcut_56 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_61 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false), (8, false), (6, false), (7, false)]) 27
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false), (8, false), (6, false), (7, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false), (8, false), (6, false), (7, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false), (8, false), (6, false), (7, false)]) 9 false ptree_61 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_66 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true)]) 17
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true)]) pcut_66 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_71 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false)]) 6
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false)]) pcut_71 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR7656
