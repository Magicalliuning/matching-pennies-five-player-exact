import TenSWAR9668Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9668

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_9668 faces_9668 (walkB rootBox [(0, false), (2, false), (5, false), (8, false), (3, true), (6, true), (4, false), (1, true), (7, true), (9, true), (4, true), (0, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, false), (3, true), (6, true), (7, true), (9, true), (4, false), (5, false), (8, false), (0, true), (0, true), (1, true), (1, true), (2, false), (1, true), (2, false), (2, false), (3, true)]) 37
      (walkP (mulMask 10 H9668 T9668) [(0, false), (2, false), (5, false), (8, false), (3, true), (6, true), (4, false), (1, true), (7, true), (9, true), (4, true), (0, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, false), (3, true), (6, true), (7, true), (9, true), (4, false), (5, false), (8, false), (0, true), (0, true), (1, true), (1, true), (2, false), (1, true), (2, false), (2, false), (3, true)])
      (walkML (initML H9668) [(0, false), (2, false), (5, false), (8, false), (3, true), (6, true), (4, false), (1, true), (7, true), (9, true), (4, true), (0, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, false), (3, true), (6, true), (7, true), (9, true), (4, false), (5, false), (8, false), (0, true), (0, true), (1, true), (1, true), (2, false), (1, true), (2, false), (2, false), (3, true)])
      (walkML (initML T9668) [(0, false), (2, false), (5, false), (8, false), (3, true), (6, true), (4, false), (1, true), (7, true), (9, true), (4, true), (0, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, false), (3, true), (6, true), (7, true), (9, true), (4, false), (5, false), (8, false), (0, true), (0, true), (1, true), (1, true), (2, false), (1, true), (2, false), (2, false), (3, true)]) 3 true ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_2 :
    checkCutNonHoles allOrds_9668 faces_9668 (walkB rootBox [(0, false), (2, false), (5, false), (8, false), (3, true), (6, true), (4, false), (1, true), (7, true), (9, true), (4, true), (0, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true)]) 19
      (walkP (mulMask 10 H9668 T9668) [(0, false), (2, false), (5, false), (8, false), (3, true), (6, true), (4, false), (1, true), (7, true), (9, true), (4, true), (0, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true)])
      (walkML (initML H9668) [(0, false), (2, false), (5, false), (8, false), (3, true), (6, true), (4, false), (1, true), (7, true), (9, true), (4, true), (0, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true)])
      (walkML (initML T9668) [(0, false), (2, false), (5, false), (8, false), (3, true), (6, true), (4, false), (1, true), (7, true), (9, true), (4, true), (0, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true)]) pcut_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_4 :
    checkChild allOrds_9668 faces_9668 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (0, false), (3, true), (6, true), (7, true), (0, true)]) 9
      (walkP (mulMask 10 H9668 T9668) [(0, true), (3, true), (6, true), (7, false), (0, false), (3, true), (6, true), (7, true), (0, true)])
      (walkML (initML H9668) [(0, true), (3, true), (6, true), (7, false), (0, false), (3, true), (6, true), (7, true), (0, true)])
      (walkML (initML T9668) [(0, true), (3, true), (6, true), (7, false), (0, false), (3, true), (6, true), (7, true), (0, true)]) 3 false ptree_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_6 :
    checkChild allOrds_9668 faces_9668 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (0, false)]) 5
      (walkP (mulMask 10 H9668 T9668) [(0, true), (3, true), (6, true), (7, false), (0, false)])
      (walkML (initML H9668) [(0, true), (3, true), (6, true), (7, false), (0, false)])
      (walkML (initML T9668) [(0, true), (3, true), (6, true), (7, false), (0, false)]) 3 false ptree_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_8 :
    checkCutNonHoles allOrds_9668 faces_9668 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (0, true), (3, true), (6, true), (7, true), (0, false)]) 9
      (walkP (mulMask 10 H9668 T9668) [(0, true), (3, true), (6, true), (7, false), (0, true), (3, true), (6, true), (7, true), (0, false)])
      (walkML (initML H9668) [(0, true), (3, true), (6, true), (7, false), (0, true), (3, true), (6, true), (7, true), (0, false)])
      (walkML (initML T9668) [(0, true), (3, true), (6, true), (7, false), (0, true), (3, true), (6, true), (7, true), (0, false)]) pcut_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10 :
    checkChild allOrds_9668 faces_9668 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (1, true), (8, false), (4, false), (5, false), (2, false), (9, true), (4, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, false), (3, true), (6, true), (7, true), (9, true)]) 25
      (walkP (mulMask 10 H9668 T9668) [(0, true), (3, true), (6, true), (7, true), (0, false), (1, true), (8, false), (4, false), (5, false), (2, false), (9, true), (4, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, false), (3, true), (6, true), (7, true), (9, true)])
      (walkML (initML H9668) [(0, true), (3, true), (6, true), (7, true), (0, false), (1, true), (8, false), (4, false), (5, false), (2, false), (9, true), (4, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, false), (3, true), (6, true), (7, true), (9, true)])
      (walkML (initML T9668) [(0, true), (3, true), (6, true), (7, true), (0, false), (1, true), (8, false), (4, false), (5, false), (2, false), (9, true), (4, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, false), (3, true), (6, true), (7, true), (9, true)]) 4 true ptree_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_12 :
    checkCutNonHoles allOrds_9668 faces_9668 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (1, true), (8, false), (4, false), (5, false), (2, false), (9, true), (4, true), (1, true), (3, true), (6, true), (7, true), (9, true)]) 17
      (walkP (mulMask 10 H9668 T9668) [(0, true), (3, true), (6, true), (7, true), (0, false), (1, true), (8, false), (4, false), (5, false), (2, false), (9, true), (4, true), (1, true), (3, true), (6, true), (7, true), (9, true)])
      (walkML (initML H9668) [(0, true), (3, true), (6, true), (7, true), (0, false), (1, true), (8, false), (4, false), (5, false), (2, false), (9, true), (4, true), (1, true), (3, true), (6, true), (7, true), (9, true)])
      (walkML (initML T9668) [(0, true), (3, true), (6, true), (7, true), (0, false), (1, true), (8, false), (4, false), (5, false), (2, false), (9, true), (4, true), (1, true), (3, true), (6, true), (7, true), (9, true)]) pcut_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_14 :
    checkChild allOrds_9668 faces_9668 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, false), (0, false), (3, false)]) 10
      (walkP (mulMask 10 H9668 T9668) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, false), (0, false), (3, false)])
      (walkML (initML H9668) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, false), (0, false), (3, false)])
      (walkML (initML T9668) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, false), (0, false), (3, false)]) 6 false ptree_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_16 :
    checkChild allOrds_9668 faces_9668 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, false)]) 8
      (walkP (mulMask 10 H9668 T9668) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, false)])
      (walkML (initML H9668) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, false)])
      (walkML (initML T9668) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, false)]) 0 true ptree_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_18 :
    checkCutNonHoles allOrds_9668 faces_9668 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, true)]) 5
      (walkP (mulMask 10 H9668 T9668) [(0, true), (3, true), (6, true), (7, true), (0, true)])
      (walkML (initML H9668) [(0, true), (3, true), (6, true), (7, true), (0, true)])
      (walkML (initML T9668) [(0, true), (3, true), (6, true), (7, true), (0, true)]) pcut_18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_20 :
    checkCutNonHoles allOrds_9668 faces_9668 rootBox 0 (mulMask 10 H9668 T9668) (initML H9668) (initML T9668) pcut_20 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9668
