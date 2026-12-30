import TenSWAR8947Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR8947

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_2 :
    checkCutNonHoles allOrds_8947 faces_8947 (walkB rootBox [(0, false), (4, false), (0, true), (2, true), (3, true)]) 5
      (walkP (mulMask 10 H8947 T8947) [(0, false), (4, false), (0, true), (2, true), (3, true)])
      (walkML (initML H8947) [(0, false), (4, false), (0, true), (2, true), (3, true)])
      (walkML (initML T8947) [(0, false), (4, false), (0, true), (2, true), (3, true)]) pcut_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_6 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, false), (3, false), (2, true), (3, true), (4, true), (0, true), (2, true)]) 8
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, false), (3, false), (2, true), (3, true), (4, true), (0, true), (2, true)])
      (walkML (initML H8947) [(0, true), (2, false), (3, false), (2, true), (3, true), (4, true), (0, true), (2, true)])
      (walkML (initML T8947) [(0, true), (2, false), (3, false), (2, true), (3, true), (4, true), (0, true), (2, true)]) 3 true ptree_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, false), (4, true), (1, false)]) 5
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, false), (4, true), (1, false)])
      (walkML (initML H8947) [(0, true), (2, true), (3, false), (4, true), (1, false)])
      (walkML (initML T8947) [(0, true), (2, true), (3, false), (4, true), (1, false)]) 9 true ptree_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_14 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false), (7, true), (8, true), (9, true), (0, false), (2, false), (9, true), (7, false), (1, true), (1, true), (1, true), (3, true), (6, false), (8, true), (9, true)]) 20
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false), (7, true), (8, true), (9, true), (0, false), (2, false), (9, true), (7, false), (1, true), (1, true), (1, true), (3, true), (6, false), (8, true), (9, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false), (7, true), (8, true), (9, true), (0, false), (2, false), (9, true), (7, false), (1, true), (1, true), (1, true), (3, true), (6, false), (8, true), (9, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false), (7, true), (8, true), (9, true), (0, false), (2, false), (9, true), (7, false), (1, true), (1, true), (1, true), (3, true), (6, false), (8, true), (9, true)]) 0 false ptree_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_18 :
    checkCutNonHoles allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false), (7, true)]) 7
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false), (7, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false), (7, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false), (7, true)]) pcut_18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_22 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, false), (7, true), (0, false), (5, false), (6, true), (7, true), (8, true), (3, false), (1, false), (5, false), (9, false), (1, false), (2, true), (4, true), (5, false), (6, true), (7, true), (0, true), (4, true), (3, true)]) 27
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, false), (7, true), (0, false), (5, false), (6, true), (7, true), (8, true), (3, false), (1, false), (5, false), (9, false), (1, false), (2, true), (4, true), (5, false), (6, true), (7, true), (0, true), (4, true), (3, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, false), (7, true), (0, false), (5, false), (6, true), (7, true), (8, true), (3, false), (1, false), (5, false), (9, false), (1, false), (2, true), (4, true), (5, false), (6, true), (7, true), (0, true), (4, true), (3, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, false), (7, true), (0, false), (5, false), (6, true), (7, true), (8, true), (3, false), (1, false), (5, false), (9, false), (1, false), (2, true), (4, true), (5, false), (6, true), (7, true), (0, true), (4, true), (3, true)]) 1 false ptree_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_26 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, false), (7, true)]) 9
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, false), (7, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, false), (7, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, false), (7, true)]) 0 true ptree_26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_30 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false), (4, true), (5, false), (6, true), (7, true), (0, true), (4, true), (3, true), (1, false), (2, true), (5, false), (6, true), (7, true), (8, false)]) 33
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false), (4, true), (5, false), (6, true), (7, true), (0, true), (4, true), (3, true), (1, false), (2, true), (5, false), (6, true), (7, true), (8, false)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false), (4, true), (5, false), (6, true), (7, true), (0, true), (4, true), (3, true), (1, false), (2, true), (5, false), (6, true), (7, true), (8, false)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false), (4, true), (5, false), (6, true), (7, true), (0, true), (4, true), (3, true), (1, false), (2, true), (5, false), (6, true), (7, true), (8, false)]) 9 false ptree_30 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_34 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true)]) 9
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true)]) 0 true ptree_34 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_38 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, false), (3, true), (6, false), (8, true), (2, true), (1, true), (4, false), (5, false), (9, true), (7, true), (0, true), (2, false), (7, false), (1, true), (3, true)]) 35
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, false), (3, true), (6, false), (8, true), (2, true), (1, true), (4, false), (5, false), (9, true), (7, true), (0, true), (2, false), (7, false), (1, true), (3, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, false), (3, true), (6, false), (8, true), (2, true), (1, true), (4, false), (5, false), (9, true), (7, true), (0, true), (2, false), (7, false), (1, true), (3, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, false), (3, true), (6, false), (8, true), (2, true), (1, true), (4, false), (5, false), (9, true), (7, true), (0, true), (2, false), (7, false), (1, true), (3, true)]) 3 true ptree_38 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_42 :
    checkCutNonHoles allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, true), (6, false), (8, true), (2, true)]) 24
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, true), (6, false), (8, true), (2, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, true), (6, false), (8, true), (2, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, true), (6, false), (8, true), (2, true)]) pcut_42 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_46 :
    checkCutNonHoles allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true)]) 9
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true)]) pcut_46 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_50 :
    checkCutNonHoles allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, true)]) 5
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, true)]) pcut_50 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_54 :
    checkCutNonHoles allOrds_8947 faces_8947 (walkB rootBox [(0, false)]) 1
      (walkP (mulMask 10 H8947 T8947) [(0, false)])
      (walkML (initML H8947) [(0, false)])
      (walkML (initML T8947) [(0, false)]) pcut_54 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR8947
