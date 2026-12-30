import TenSWAR8947Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR8947

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, false), (4, false), (0, true), (2, true), (3, true), (4, true), (0, true), (2, true), (3, true), (4, true), (2, true)]) 11
      (walkP (mulMask 10 H8947 T8947) [(0, false), (4, false), (0, true), (2, true), (3, true), (4, true), (0, true), (2, true), (3, true), (4, true), (2, true)])
      (walkML (initML H8947) [(0, false), (4, false), (0, true), (2, true), (3, true), (4, true), (0, true), (2, true), (3, true), (4, true), (2, true)])
      (walkML (initML T8947) [(0, false), (4, false), (0, true), (2, true), (3, true), (4, true), (0, true), (2, true), (3, true), (4, true), (2, true)]) 3 true ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_4 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, false), (4, true), (0, true), (2, true), (3, true)]) 5
      (walkP (mulMask 10 H8947 T8947) [(0, false), (4, true), (0, true), (2, true), (3, true)])
      (walkML (initML H8947) [(0, false), (4, true), (0, true), (2, true), (3, true)])
      (walkML (initML T8947) [(0, false), (4, true), (0, true), (2, true), (3, true)]) 5 true ptree_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, false), (3, true), (4, true)]) 4
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, false), (3, true), (4, true)])
      (walkML (initML H8947) [(0, true), (2, false), (3, true), (4, true)])
      (walkML (initML T8947) [(0, true), (2, false), (3, true), (4, true)]) 1 true ptree_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_12 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false), (7, true), (8, true), (9, true), (0, false), (2, false), (9, true), (7, false), (1, true), (1, true), (1, true), (3, true), (6, false), (8, true), (9, true), (0, true), (6, false), (8, true), (2, true), (1, true), (3, true), (4, true), (5, false), (9, true)]) 29
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false), (7, true), (8, true), (9, true), (0, false), (2, false), (9, true), (7, false), (1, true), (1, true), (1, true), (3, true), (6, false), (8, true), (9, true), (0, true), (6, false), (8, true), (2, true), (1, true), (3, true), (4, true), (5, false), (9, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false), (7, true), (8, true), (9, true), (0, false), (2, false), (9, true), (7, false), (1, true), (1, true), (1, true), (3, true), (6, false), (8, true), (9, true), (0, true), (6, false), (8, true), (2, true), (1, true), (3, true), (4, true), (5, false), (9, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false), (7, true), (8, true), (9, true), (0, false), (2, false), (9, true), (7, false), (1, true), (1, true), (1, true), (3, true), (6, false), (8, true), (9, true), (0, true), (6, false), (8, true), (2, true), (1, true), (3, true), (4, true), (5, false), (9, true)]) 7 true ptree_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_16 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false), (7, true), (8, true), (9, true), (0, false)]) 10
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false), (7, true), (8, true), (9, true), (0, false)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false), (7, true), (8, true), (9, true), (0, false)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false), (7, true), (8, true), (9, true), (0, false)]) 2 true ptree_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_20 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, false), (9, false), (5, false)]) 7
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, false), (5, false)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, false), (5, false)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, false), (5, false)]) 6 true ptree_20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_24 :
    checkCutNonHoles allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, false), (7, true), (0, false), (5, false), (6, true), (7, true), (8, true), (3, false), (1, false), (5, false), (9, false)]) 18
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, false), (7, true), (0, false), (5, false), (6, true), (7, true), (8, true), (3, false), (1, false), (5, false), (9, false)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, false), (7, true), (0, false), (5, false), (6, true), (7, true), (8, true), (3, false), (1, false), (5, false), (9, false)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, false), (7, true), (0, false), (5, false), (6, true), (7, true), (8, true), (3, false), (1, false), (5, false), (9, false)]) pcut_24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_28 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false), (4, true), (5, false), (6, true), (7, true), (0, true), (4, true), (3, false), (1, false), (2, true), (5, false), (6, true), (7, true), (8, false), (9, true), (3, true), (0, false), (9, false)]) 37
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false), (4, true), (5, false), (6, true), (7, true), (0, true), (4, true), (3, false), (1, false), (2, true), (5, false), (6, true), (7, true), (8, false), (9, true), (3, true), (0, false), (9, false)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false), (4, true), (5, false), (6, true), (7, true), (0, true), (4, true), (3, false), (1, false), (2, true), (5, false), (6, true), (7, true), (8, false), (9, true), (3, true), (0, false), (9, false)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false), (4, true), (5, false), (6, true), (7, true), (0, true), (4, true), (3, false), (1, false), (2, true), (5, false), (6, true), (7, true), (8, false), (9, true), (3, true), (0, false), (9, false)]) 1 false ptree_28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_32 :
    checkCutNonHoles allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false), (4, true)]) 21
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false), (4, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false), (4, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false), (4, true)]) pcut_32 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_36 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true)]) 6
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true)]) 6 false ptree_36 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_40 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, true), (6, false), (8, true), (2, true), (1, true), (3, true), (4, false), (5, false), (9, true), (7, true), (0, false), (2, false), (7, false), (1, true), (3, true), (3, true), (4, false), (5, false), (5, false), (5, false), (6, false), (1, true), (3, true), (6, false), (6, false), (8, true), (1, true), (8, true), (8, true), (9, true), (9, true), (9, true), (5, false)]) 53
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, true), (6, false), (8, true), (2, true), (1, true), (3, true), (4, false), (5, false), (9, true), (7, true), (0, false), (2, false), (7, false), (1, true), (3, true), (3, true), (4, false), (5, false), (5, false), (5, false), (6, false), (1, true), (3, true), (6, false), (6, false), (8, true), (1, true), (8, true), (8, true), (9, true), (9, true), (9, true), (5, false)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, true), (6, false), (8, true), (2, true), (1, true), (3, true), (4, false), (5, false), (9, true), (7, true), (0, false), (2, false), (7, false), (1, true), (3, true), (3, true), (4, false), (5, false), (5, false), (5, false), (6, false), (1, true), (3, true), (6, false), (6, false), (8, true), (1, true), (8, true), (8, true), (9, true), (9, true), (9, true), (5, false)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, true), (6, false), (8, true), (2, true), (1, true), (3, true), (4, false), (5, false), (9, true), (7, true), (0, false), (2, false), (7, false), (1, true), (3, true), (3, true), (4, false), (5, false), (5, false), (5, false), (6, false), (1, true), (3, true), (6, false), (6, false), (8, true), (1, true), (8, true), (8, true), (9, true), (9, true), (9, true), (5, false)]) 6 false ptree_40 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_44 :
    checkCutNonHoles allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false)]) 15
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false)]) pcut_44 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_48 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, true), (5, true)]) 6
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, true)]) 0 false ptree_48 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_52 :
    checkCutNonHoles allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, false)]) 3
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, false)])
      (walkML (initML H8947) [(0, true), (2, true), (3, false)])
      (walkML (initML T8947) [(0, true), (2, true), (3, false)]) pcut_52 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR8947
