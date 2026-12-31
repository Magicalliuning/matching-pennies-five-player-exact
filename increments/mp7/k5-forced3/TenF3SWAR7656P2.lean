import TenF3SWAR7656Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR7656

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_2 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true)]) 9
      (walkP (mulMask 10 H7656 T7656) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true)])
      (walkML (initML H7656) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true)])
      (walkML (initML T7656) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true)]) pcut_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, false)]) 7
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, false)]) 8 true ptree_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_12 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true), (5, false), (9, true), (9, true), (1, false), (7, true), (4, true), (2, false), (0, true), (6, false), (7, true), (9, true)]) 22
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true), (5, false), (9, true), (9, true), (1, false), (7, true), (4, true), (2, false), (0, true), (6, false), (7, true), (9, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true), (5, false), (9, true), (9, true), (1, false), (7, true), (4, true), (2, false), (0, true), (6, false), (7, true), (9, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true), (5, false), (9, true), (9, true), (1, false), (7, true), (4, true), (2, false), (0, true), (6, false), (7, true), (9, true)]) 1 false ptree_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_17 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true)]) 11
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true)]) pcut_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_22 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, false), (0, true), (8, true)]) 5
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, false), (0, true), (8, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, false), (0, true), (8, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, false), (0, true), (8, true)]) pcut_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_27 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true), (8, true), (8, false), (4, false), (7, false), (6, false), (9, false), (5, false), (1, true), (2, true), (3, true), (6, false), (7, false), (9, false), (4, true), (2, true)]) 23
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true), (8, true), (8, false), (4, false), (7, false), (6, false), (9, false), (5, false), (1, true), (2, true), (3, true), (6, false), (7, false), (9, false), (4, true), (2, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true), (8, true), (8, false), (4, false), (7, false), (6, false), (9, false), (5, false), (1, true), (2, true), (3, true), (6, false), (7, false), (9, false), (4, true), (2, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true), (8, true), (8, false), (4, false), (7, false), (6, false), (9, false), (5, false), (1, true), (2, true), (3, true), (6, false), (7, false), (9, false), (4, true), (2, true)]) 5 true ptree_27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_32 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true)]) 7
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true)]) pcut_32 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_37 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, false), (1, false), (2, true), (9, true), (6, true), (6, true)]) 10
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, false), (2, true), (9, true), (6, true), (6, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, false), (2, true), (9, true), (6, true), (6, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, false), (2, true), (9, true), (6, true), (6, true)]) 6 true ptree_37 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_42 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (8, false), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false), (8, true), (0, false), (1, true), (1, true), (2, true), (2, true), (3, true), (3, true), (4, false), (5, false), (8, false), (1, true), (2, true), (3, true), (6, false), (6, false), (6, false), (7, false), (7, false), (7, false)]) 50
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (8, false), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false), (8, true), (0, false), (1, true), (1, true), (2, true), (2, true), (3, true), (3, true), (4, false), (5, false), (8, false), (1, true), (2, true), (3, true), (6, false), (6, false), (6, false), (7, false), (7, false), (7, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (8, false), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false), (8, true), (0, false), (1, true), (1, true), (2, true), (2, true), (3, true), (3, true), (4, false), (5, false), (8, false), (1, true), (2, true), (3, true), (6, false), (6, false), (6, false), (7, false), (7, false), (7, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (8, false), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false), (8, true), (0, false), (1, true), (1, true), (2, true), (2, true), (3, true), (3, true), (4, false), (5, false), (8, false), (1, true), (2, true), (3, true), (6, false), (6, false), (6, false), (7, false), (7, false), (7, false)]) 9 false ptree_42 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_47 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false)]) 9
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false)]) 4 false ptree_47 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_52 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, false), (5, true), (3, false), (6, true), (9, true), (9, true), (8, false), (0, true), (5, true), (6, true), (7, false), (9, true), (1, true), (2, true), (0, true), (3, false), (4, false), (5, true), (6, true), (7, false), (9, true), (8, true), (0, true)]) 31
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, false), (5, true), (3, false), (6, true), (9, true), (9, true), (8, false), (0, true), (5, true), (6, true), (7, false), (9, true), (1, true), (2, true), (0, true), (3, false), (4, false), (5, true), (6, true), (7, false), (9, true), (8, true), (0, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, false), (5, true), (3, false), (6, true), (9, true), (9, true), (8, false), (0, true), (5, true), (6, true), (7, false), (9, true), (1, true), (2, true), (0, true), (3, false), (4, false), (5, true), (6, true), (7, false), (9, true), (8, true), (0, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, false), (5, true), (3, false), (6, true), (9, true), (9, true), (8, false), (0, true), (5, true), (6, true), (7, false), (9, true), (1, true), (2, true), (0, true), (3, false), (4, false), (5, true), (6, true), (7, false), (9, true), (8, true), (0, true)]) 1 false ptree_52 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_57 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, false), (0, true), (4, true), (5, true), (6, false), (2, true), (3, false), (7, false), (8, true), (6, false), (7, false), (9, false), (1, true), (2, false), (8, false), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false)]) 37
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, false), (0, true), (4, true), (5, true), (6, false), (2, true), (3, false), (7, false), (8, true), (6, false), (7, false), (9, false), (1, true), (2, false), (8, false), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, false), (0, true), (4, true), (5, true), (6, false), (2, true), (3, false), (7, false), (8, true), (6, false), (7, false), (9, false), (1, true), (2, false), (8, false), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, false), (0, true), (4, true), (5, true), (6, false), (2, true), (3, false), (7, false), (8, true), (6, false), (7, false), (9, false), (1, true), (2, false), (8, false), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false)]) 9 false ptree_57 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_62 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false), (8, true), (6, false), (7, false), (9, false), (0, true), (1, false), (2, false), (8, false), (3, false), (4, true), (5, true), (6, false), (7, false)]) 37
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false), (8, true), (6, false), (7, false), (9, false), (0, true), (1, false), (2, false), (8, false), (3, false), (4, true), (5, true), (6, false), (7, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false), (8, true), (6, false), (7, false), (9, false), (0, true), (1, false), (2, false), (8, false), (3, false), (4, true), (5, true), (6, false), (7, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false), (8, true), (6, false), (7, false), (9, false), (0, true), (1, false), (2, false), (8, false), (3, false), (4, true), (5, true), (6, false), (7, false)]) 9 false ptree_62 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_67 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true)]) 10
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true)]) pcut_67 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_72 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true)]) 4
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true)]) pcut_72 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR7656
