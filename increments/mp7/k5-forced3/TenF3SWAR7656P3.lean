import TenF3SWAR7656Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR7656

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_3 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true)]) 7
      (walkP (mulMask 10 H7656 T7656) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true)])
      (walkML (initML H7656) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true)])
      (walkML (initML T7656) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true)]) 3 false ptree_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, false), (1, false), (5, true), (2, false), (0, true), (5, true), (5, true), (1, true), (2, true), (7, false), (7, false), (7, false), (4, true), (4, true), (4, true), (6, false), (6, false), (6, false)]) 27
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, false), (1, false), (5, true), (2, false), (0, true), (5, true), (5, true), (1, true), (2, true), (7, false), (7, false), (7, false), (4, true), (4, true), (4, true), (6, false), (6, false), (6, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, false), (1, false), (5, true), (2, false), (0, true), (5, true), (5, true), (1, true), (2, true), (7, false), (7, false), (7, false), (4, true), (4, true), (4, true), (6, false), (6, false), (6, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, false), (1, false), (5, true), (2, false), (0, true), (5, true), (5, true), (1, true), (2, true), (7, false), (7, false), (7, false), (4, true), (4, true), (4, true), (6, false), (6, false), (6, false)]) 9 false ptree_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_13 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true), (5, true), (1, false), (2, false), (0, true), (4, true), (5, true), (6, false), (7, false), (1, false), (4, true), (5, true), (6, false), (7, false), (2, true), (6, false), (7, false)]) 27
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true), (5, true), (1, false), (2, false), (0, true), (4, true), (5, true), (6, false), (7, false), (1, false), (4, true), (5, true), (6, false), (7, false), (2, true), (6, false), (7, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true), (5, true), (1, false), (2, false), (0, true), (4, true), (5, true), (6, false), (7, false), (1, false), (4, true), (5, true), (6, false), (7, false), (2, true), (6, false), (7, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true), (5, true), (1, false), (2, false), (0, true), (4, true), (5, true), (6, false), (7, false), (1, false), (4, true), (5, true), (6, false), (7, false), (2, true), (6, false), (7, false)]) 9 true ptree_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_18 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true)]) 9
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true)]) pcut_18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_23 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, false)]) 3
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, false)]) 0 false ptree_23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_28 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true), (8, true), (8, false), (4, false), (7, false), (6, false), (9, false), (5, false), (1, true), (2, true), (3, true), (6, false), (7, false), (9, false)]) 21
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true), (8, true), (8, false), (4, false), (7, false), (6, false), (9, false), (5, false), (1, true), (2, true), (3, true), (6, false), (7, false), (9, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true), (8, true), (8, false), (4, false), (7, false), (6, false), (9, false), (5, false), (1, true), (2, true), (3, true), (6, false), (7, false), (9, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true), (8, true), (8, false), (4, false), (7, false), (6, false), (9, false), (5, false), (1, true), (2, true), (3, true), (6, false), (7, false), (9, false)]) 4 false ptree_28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_33 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, false), (9, true), (6, true), (7, true)]) 7
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, false), (9, true), (6, true), (7, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, false), (9, true), (6, true), (7, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, false), (9, true), (6, true), (7, true)]) 0 true ptree_33 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_38 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, false), (1, false), (2, true), (9, true)]) 8
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, false), (2, true), (9, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, false), (2, true), (9, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, false), (2, true), (9, true)]) pcut_38 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_43 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (8, false), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false)]) 30
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (8, false), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (8, false), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (8, false), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false)]) 8 false ptree_43 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_48 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false)]) 9
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false)]) pcut_48 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_53 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, false), (5, true), (3, false), (6, true), (9, true), (9, true), (8, false), (0, true), (5, true), (6, true)]) 18
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, false), (5, true), (3, false), (6, true), (9, true), (9, true), (8, false), (0, true), (5, true), (6, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, false), (5, true), (3, false), (6, true), (9, true), (9, true), (8, false), (0, true), (5, true), (6, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, false), (5, true), (3, false), (6, true), (9, true), (9, true), (8, false), (0, true), (5, true), (6, true)]) pcut_53 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_58 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, false), (0, true), (4, true), (5, true), (6, false), (2, true), (3, false), (7, false), (8, true), (6, false), (7, false), (9, true), (1, true), (2, false), (8, false), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false)]) 37
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, false), (0, true), (4, true), (5, true), (6, false), (2, true), (3, false), (7, false), (8, true), (6, false), (7, false), (9, true), (1, true), (2, false), (8, false), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, false), (0, true), (4, true), (5, true), (6, false), (2, true), (3, false), (7, false), (8, true), (6, false), (7, false), (9, true), (1, true), (2, false), (8, false), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, false), (0, true), (4, true), (5, true), (6, false), (2, true), (3, false), (7, false), (8, true), (6, false), (7, false), (9, true), (1, true), (2, false), (8, false), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false)]) 9 false ptree_58 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_63 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false), (8, true), (6, false), (7, false), (9, true), (0, true), (1, false), (2, false), (8, false), (3, false), (4, true), (5, true), (6, false), (7, false)]) 37
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false), (8, true), (6, false), (7, false), (9, true), (0, true), (1, false), (2, false), (8, false), (3, false), (4, true), (5, true), (6, false), (7, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false), (8, true), (6, false), (7, false), (9, true), (0, true), (1, false), (2, false), (8, false), (3, false), (4, true), (5, true), (6, false), (7, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false), (8, true), (6, false), (7, false), (9, true), (0, true), (1, false), (2, false), (8, false), (3, false), (4, true), (5, true), (6, false), (7, false)]) 9 false ptree_63 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_68 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true)]) 9
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true)]) pcut_68 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_73 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, false)]) 3
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, false)]) pcut_73 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR7656
