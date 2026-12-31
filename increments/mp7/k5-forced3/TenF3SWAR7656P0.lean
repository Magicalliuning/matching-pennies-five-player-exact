import TenF3SWAR7656Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR7656

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true), (0, true), (0, true)]) 11
      (walkP (mulMask 10 H7656 T7656) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true), (0, true), (0, true)])
      (walkML (initML H7656) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true), (0, true), (0, true)])
      (walkML (initML T7656) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true), (0, true), (0, true)]) 0 false ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_5 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, false), (3, true), (2, true)]) 3
      (walkP (mulMask 10 H7656 T7656) [(1, false), (3, true), (2, true)])
      (walkML (initML H7656) [(1, false), (3, true), (2, true)])
      (walkML (initML T7656) [(1, false), (3, true), (2, true)]) 0 true ptree_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, false), (1, false)]) 11
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, false), (1, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, false), (1, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, false), (1, false)]) 5 false ptree_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_15 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true), (5, true), (1, false), (2, false), (0, true), (4, true), (5, true), (6, false), (7, false), (1, false)]) 20
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true), (5, true), (1, false), (2, false), (0, true), (4, true), (5, true), (6, false), (7, false), (1, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true), (5, true), (1, false), (2, false), (0, true), (4, true), (5, true), (6, false), (7, false), (1, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true), (5, true), (1, false), (2, false), (0, true), (4, true), (5, true), (6, false), (7, false), (1, false)]) pcut_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_20 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, true), (8, false), (0, true)]) 10
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, true), (8, false), (0, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, true), (8, false), (0, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, true), (8, false), (0, true)]) pcut_20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_25 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, false)]) 7
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, false)]) 8 false ptree_25 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_30 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true), (8, true), (8, false)]) 10
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true), (8, true), (8, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true), (8, true), (8, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true), (8, true), (8, false)]) pcut_30 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_35 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, false), (9, true)]) 5
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, false), (9, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, false), (9, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, false), (9, true)]) 6 false ptree_35 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_40 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (8, false), (6, false), (7, false), (9, false), (4, false), (1, true), (2, true), (3, true), (6, false), (5, true)]) 27
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (8, false), (6, false), (7, false), (9, false), (4, false), (1, true), (2, true), (3, true), (6, false), (5, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (8, false), (6, false), (7, false), (9, false), (4, false), (1, true), (2, true), (3, true), (6, false), (5, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (8, false), (6, false), (7, false), (9, false), (4, false), (1, true), (2, true), (3, true), (6, false), (5, true)]) 0 false ptree_40 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_45 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false)]) 13
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false)]) pcut_45 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_50 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, false), (1, false)]) 6
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, false)]) pcut_50 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_55 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, false), (3, false), (7, true), (9, true), (9, true), (8, false), (0, true), (4, true), (6, false), (7, true), (9, true), (1, true), (2, true), (0, true), (3, false), (4, true), (5, false), (6, false), (7, true), (9, true), (8, true), (0, true)]) 31
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, false), (3, false), (7, true), (9, true), (9, true), (8, false), (0, true), (4, true), (6, false), (7, true), (9, true), (1, true), (2, true), (0, true), (3, false), (4, true), (5, false), (6, false), (7, true), (9, true), (8, true), (0, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, false), (3, false), (7, true), (9, true), (9, true), (8, false), (0, true), (4, true), (6, false), (7, true), (9, true), (1, true), (2, true), (0, true), (3, false), (4, true), (5, false), (6, false), (7, true), (9, true), (8, true), (0, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, false), (3, false), (7, true), (9, true), (9, true), (8, false), (0, true), (4, true), (6, false), (7, true), (9, true), (1, true), (2, true), (0, true), (3, false), (4, true), (5, false), (6, false), (7, true), (9, true), (8, true), (0, true)]) 1 false ptree_55 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_60 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, false), (0, true), (4, true), (5, true), (6, false), (2, true), (3, false), (7, false)]) 24
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, false), (0, true), (4, true), (5, true), (6, false), (2, true), (3, false), (7, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, false), (0, true), (4, true), (5, true), (6, false), (2, true), (3, false), (7, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, false), (0, true), (4, true), (5, true), (6, false), (2, true), (3, false), (7, false)]) pcut_60 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_65 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false), (8, true)]) 25
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false), (8, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false), (8, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false), (8, true)]) pcut_65 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_70 :
    checkCutNonHoles allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, true)]) 7
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, true)]) pcut_70 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR7656
