import TenSWAR8947Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR8947

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_3 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, false), (4, true), (0, true), (2, true), (3, true), (5, false)]) 6
      (walkP (mulMask 10 H8947 T8947) [(0, false), (4, true), (0, true), (2, true), (3, true), (5, false)])
      (walkML (initML H8947) [(0, false), (4, true), (0, true), (2, true), (3, true), (5, false)])
      (walkML (initML T8947) [(0, false), (4, true), (0, true), (2, true), (3, true), (5, false)]) 9 true ptree_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_7 :
    checkCutNonHoles allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, false), (3, false), (2, true), (3, true), (4, true)]) 6
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, false), (3, false), (2, true), (3, true), (4, true)])
      (walkML (initML H8947) [(0, true), (2, false), (3, false), (2, true), (3, true), (4, true)])
      (walkML (initML T8947) [(0, true), (2, false), (3, false), (2, true), (3, true), (4, true)]) pcut_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_11 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, false), (4, true), (1, true)]) 5
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, false), (4, true), (1, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, false), (4, true), (1, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, false), (4, true), (1, true)]) 8 true ptree_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_15 :
    checkCutNonHoles allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false), (7, true), (8, true), (9, true), (0, false), (2, false), (9, true), (7, false)]) 13
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false), (7, true), (8, true), (9, true), (0, false), (2, false), (9, true), (7, false)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false), (7, true), (8, true), (9, true), (0, false), (2, false), (9, true), (7, false)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false), (7, true), (8, true), (9, true), (0, false), (2, false), (9, true), (7, false)]) pcut_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_19 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, false), (9, false), (5, false), (6, false), (7, false)]) 9
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, false), (5, false), (6, false), (7, false)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, false), (5, false), (6, false), (7, false)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, false), (5, false), (6, false), (7, false)]) 8 true ptree_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_23 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, false), (7, true), (0, false), (5, false), (6, true), (7, true), (8, true), (3, false), (1, false), (5, false), (9, false), (1, false), (2, true), (4, true), (5, false), (6, true), (7, true)]) 24
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, false), (7, true), (0, false), (5, false), (6, true), (7, true), (8, true), (3, false), (1, false), (5, false), (9, false), (1, false), (2, true), (4, true), (5, false), (6, true), (7, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, false), (7, true), (0, false), (5, false), (6, true), (7, true), (8, true), (3, false), (1, false), (5, false), (9, false), (1, false), (2, true), (4, true), (5, false), (6, true), (7, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, false), (7, true), (0, false), (5, false), (6, true), (7, true), (8, true), (3, false), (1, false), (5, false), (9, false), (1, false), (2, true), (4, true), (5, false), (6, true), (7, true)]) 0 false ptree_23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_27 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false), (4, true), (5, false), (6, true), (7, true), (0, false), (2, true), (4, true), (3, true), (1, false), (5, false), (6, true), (7, true), (8, false), (9, true), (0, true), (3, false), (9, false)]) 37
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false), (4, true), (5, false), (6, true), (7, true), (0, false), (2, true), (4, true), (3, true), (1, false), (5, false), (6, true), (7, true), (8, false), (9, true), (0, true), (3, false), (9, false)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false), (4, true), (5, false), (6, true), (7, true), (0, false), (2, true), (4, true), (3, true), (1, false), (5, false), (6, true), (7, true), (8, false), (9, true), (0, true), (3, false), (9, false)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false), (4, true), (5, false), (6, true), (7, true), (0, false), (2, true), (4, true), (3, true), (1, false), (5, false), (6, true), (7, true), (8, false), (9, true), (0, true), (3, false), (9, false)]) 1 false ptree_27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_31 :
    checkCutNonHoles allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false), (4, true), (5, false), (6, true), (7, true), (0, true), (4, true), (3, true)]) 27
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false), (4, true), (5, false), (6, true), (7, true), (0, true), (4, true), (3, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false), (4, true), (5, false), (6, true), (7, true), (0, true), (4, true), (3, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false), (4, true), (5, false), (6, true), (7, true), (0, true), (4, true), (3, true)]) pcut_31 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_35 :
    checkCutNonHoles allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true)]) 8
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true)]) pcut_35 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_39 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, true), (6, false), (8, true), (2, false), (1, true), (3, true), (4, false), (5, false), (9, true), (7, true), (2, true), (0, false), (7, false), (1, true), (3, true)]) 35
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, true), (6, false), (8, true), (2, false), (1, true), (3, true), (4, false), (5, false), (9, true), (7, true), (2, true), (0, false), (7, false), (1, true), (3, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, true), (6, false), (8, true), (2, false), (1, true), (3, true), (4, false), (5, false), (9, true), (7, true), (2, true), (0, false), (7, false), (1, true), (3, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, true), (6, false), (8, true), (2, false), (1, true), (3, true), (4, false), (5, false), (9, true), (7, true), (2, true), (0, false), (7, false), (1, true), (3, true)]) 3 true ptree_39 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_43 :
    checkCutNonHoles allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, false)]) 21
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, false)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, false)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, false)]) pcut_43 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_47 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false)]) 6
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false)]) 9 false ptree_47 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_51 :
    checkCutNonHoles allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, false)]) 4
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, false)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, false)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, false)]) pcut_51 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_55 :
    checkCutNonHoles allOrds_8947 faces_8947 rootBox 0 (mulMask 10 H8947 T8947) (initML H8947) (initML T8947) pcut_55 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR8947
