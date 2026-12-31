import TenF3SWAR7656Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR7656

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_4 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, false), (3, true), (2, true), (0, false)]) 4
      (walkP (mulMask 10 H7656 T7656) [(1, false), (3, true), (2, true), (0, false)])
      (walkML (initML H7656) [(1, false), (3, true), (2, true), (0, false)])
      (walkML (initML T7656) [(1, false), (3, true), (2, true), (0, false)]) 6 true ptree_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_9 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, false), (1, false), (5, true), (2, false), (0, true), (5, true), (5, true), (1, true), (2, true), (7, false)]) 19
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, false), (1, false), (5, true), (2, false), (0, true), (5, true), (5, true), (1, true), (2, true), (7, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, false), (1, false), (5, true), (2, false), (0, true), (5, true), (5, true), (1, true), (2, true), (7, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, false), (1, false), (5, true), (2, false), (0, true), (5, true), (5, true), (1, true), (2, true), (7, false)]) pcut_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_14 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true), (5, true), (1, false), (2, false), (0, true), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (4, true), (5, true), (6, false), (6, false), (7, false), (7, false)]) 27
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true), (5, true), (1, false), (2, false), (0, true), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (4, true), (5, true), (6, false), (6, false), (7, false), (7, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true), (5, true), (1, false), (2, false), (0, true), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (4, true), (5, true), (6, false), (6, false), (7, false), (7, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true), (5, true), (1, false), (2, false), (0, true), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (4, true), (5, true), (6, false), (6, false), (7, false), (7, false)]) 9 true ptree_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_19 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, true), (8, false), (0, true), (0, true)]) 11
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, true), (8, false), (0, true), (0, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, true), (8, false), (0, true), (0, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, true), (8, false), (0, true), (0, true)]) 4 true ptree_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_24 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, false), (9, false), (0, false)]) 6
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, false)]) 6 true ptree_24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_29 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true), (8, true), (8, false), (4, false), (7, false), (6, false), (9, false), (5, false)]) 15
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true), (8, true), (8, false), (4, false), (7, false), (6, false), (9, false), (5, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true), (8, true), (8, false), (4, false), (7, false), (6, false), (9, false), (5, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true), (8, true), (8, false), (4, false), (7, false), (6, false), (9, false), (5, false)]) pcut_29 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_34 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, false), (9, true), (6, true)]) 6
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, false), (9, true), (6, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, false), (9, true), (6, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, false), (9, true), (6, true)]) 7 false ptree_34 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_39 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, false), (1, false), (2, true)]) 7
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, false), (2, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, false), (2, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, false), (2, true)]) pcut_39 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_44 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (8, false)]) 18
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (8, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (8, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (8, false)]) pcut_44 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_49 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true)]) 7
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true)]) 3 false ptree_49 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_54 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, false), (3, false), (7, true), (9, true), (9, true), (8, false), (0, true), (4, true), (6, false), (7, true), (9, true), (1, false), (4, true), (6, false), (7, true), (2, true), (0, true), (3, false), (5, false), (9, true)]) 29
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, false), (3, false), (7, true), (9, true), (9, true), (8, false), (0, true), (4, true), (6, false), (7, true), (9, true), (1, false), (4, true), (6, false), (7, true), (2, true), (0, true), (3, false), (5, false), (9, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, false), (3, false), (7, true), (9, true), (9, true), (8, false), (0, true), (4, true), (6, false), (7, true), (9, true), (1, false), (4, true), (6, false), (7, true), (2, true), (0, true), (3, false), (5, false), (9, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, false), (3, false), (7, true), (9, true), (9, true), (8, false), (0, true), (4, true), (6, false), (7, true), (9, true), (1, false), (4, true), (6, false), (7, true), (2, true), (0, true), (3, false), (5, false), (9, true)]) 8 true ptree_54 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_59 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, false), (0, true), (4, true), (5, true), (6, false), (2, true), (3, false), (7, false), (8, true), (6, false), (7, false), (9, false)]) 28
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, false), (0, true), (4, true), (5, true), (6, false), (2, true), (3, false), (7, false), (8, true), (6, false), (7, false), (9, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, false), (0, true), (4, true), (5, true), (6, false), (2, true), (3, false), (7, false), (8, true), (6, false), (7, false), (9, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, false), (0, true), (4, true), (5, true), (6, false), (2, true), (3, false), (7, false), (8, true), (6, false), (7, false), (9, false)]) pcut_59 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_64 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false), (8, true), (6, false), (7, false), (9, false)]) 28
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false), (8, true), (6, false), (7, false), (9, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false), (8, true), (6, false), (7, false), (9, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false), (8, true), (6, false), (7, false), (9, false)]) pcut_64 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_69 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, true)]) 7
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, true)]) 2 true ptree_69 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_74 :
    checkCutNonHoles allOrds_7656 faces_7656 rootBox 0 (mulMask 10 H7656 T7656) (initML H7656) (initML T7656) pcut_74 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR7656
