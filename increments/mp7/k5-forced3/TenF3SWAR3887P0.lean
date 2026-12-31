import TenF3SWAR3887Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3887

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true), (1, true), (3, true)]) 9
      (walkP (mulMask 10 H3887 T3887) [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true), (1, true), (3, true)])
      (walkML (initML H3887) [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true), (1, true), (3, true)])
      (walkML (initML T3887) [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true), (1, true), (3, true)]) 2 true ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_3 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, false)]) 8
      (walkP (mulMask 10 H3887 T3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, false)])
      (walkML (initML H3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, false)])
      (walkML (initML T3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, false)]) 3 true ptree_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_6 :
    checkCutNonHoles allOrds_3887 faces_3887 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true)]) 10
      (walkP (mulMask 10 H3887 T3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true)])
      (walkML (initML H3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true)])
      (walkML (initML T3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true)]) pcut_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_9 :
    checkCutNonHoles allOrds_3887 faces_3887 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, false)]) 5
      (walkP (mulMask 10 H3887 T3887) [(0, false), (0, true), (1, true), (3, true), (0, false)])
      (walkML (initML H3887) [(0, false), (0, true), (1, true), (3, true), (0, false)])
      (walkML (initML T3887) [(0, false), (0, true), (1, true), (3, true), (0, false)]) pcut_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_12 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, false), (3, true), (1, true), (3, false)]) 5
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, false), (3, true), (1, true), (3, false)])
      (walkML (initML H3887) [(0, true), (1, false), (3, true), (1, true), (3, false)])
      (walkML (initML T3887) [(0, true), (1, false), (3, true), (1, true), (3, false)]) 7 true ptree_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_15 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, false), (9, false), (3, true), (6, false), (7, false), (0, true)]) 9
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, false), (9, false), (3, true), (6, false), (7, false), (0, true)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, false), (9, false), (3, true), (6, false), (7, false), (0, true)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, false), (9, false), (3, true), (6, false), (7, false), (0, true)]) 1 true ptree_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_18 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, false), (9, true), (8, true), (4, true)]) 7
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, false), (9, true), (8, true), (4, true)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, false), (9, true), (8, true), (4, true)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, false), (9, true), (8, true), (4, true)]) 7 false ptree_18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_21 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, false), (8, false), (4, true), (1, true), (3, true)]) 11
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, false), (8, false), (4, true), (1, true), (3, true)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, false), (8, false), (4, true), (1, true), (3, true)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, false), (8, false), (4, true), (1, true), (3, true)]) 4 true ptree_21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_24 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true), (6, false), (0, false), (8, false), (5, true), (9, false), (1, false), (2, true), (4, true), (7, false), (9, false)]) 19
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true), (6, false), (0, false), (8, false), (5, true), (9, false), (1, false), (2, true), (4, true), (7, false), (9, false)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true), (6, false), (0, false), (8, false), (5, true), (9, false), (1, false), (2, true), (4, true), (7, false), (9, false)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true), (6, false), (0, false), (8, false), (5, true), (9, false), (1, false), (2, true), (4, true), (7, false), (9, false)]) 0 false ptree_24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_27 :
    checkCutNonHoles allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false)]) 8
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false)]) pcut_27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_30 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false), (8, false), (9, false), (9, false), (7, false), (2, true), (1, false), (4, true), (9, false), (0, false), (2, true), (3, true), (4, true), (7, false), (1, true), (5, false), (8, false)]) 27
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false), (8, false), (9, false), (9, false), (7, false), (2, true), (1, false), (4, true), (9, false), (0, false), (2, true), (3, true), (4, true), (7, false), (1, true), (5, false), (8, false)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false), (8, false), (9, false), (9, false), (7, false), (2, true), (1, false), (4, true), (9, false), (0, false), (2, true), (3, true), (4, true), (7, false), (1, true), (5, false), (8, false)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false), (8, false), (9, false), (9, false), (7, false), (2, true), (1, false), (4, true), (9, false), (0, false), (2, true), (3, true), (4, true), (7, false), (1, true), (5, false), (8, false)]) 9 false ptree_30 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_33 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false), (8, false), (9, false), (9, false), (7, false), (2, true), (1, false), (4, true), (9, false), (0, true), (4, true), (7, false), (1, true), (2, true), (3, true), (5, false), (8, false), (9, false)]) 28
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false), (8, false), (9, false), (9, false), (7, false), (2, true), (1, false), (4, true), (9, false), (0, true), (4, true), (7, false), (1, true), (2, true), (3, true), (5, false), (8, false), (9, false)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false), (8, false), (9, false), (9, false), (7, false), (2, true), (1, false), (4, true), (9, false), (0, true), (4, true), (7, false), (1, true), (2, true), (3, true), (5, false), (8, false), (9, false)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false), (8, false), (9, false), (9, false), (7, false), (2, true), (1, false), (4, true), (9, false), (0, true), (4, true), (7, false), (1, true), (2, true), (3, true), (5, false), (8, false), (9, false)]) 6 false ptree_33 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_36 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false)]) 9
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false)]) 6 true ptree_36 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_39 :
    checkCutNonHoles allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true)]) 4
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true)]) pcut_39 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_42 :
    checkCutNonHoles allOrds_3887 faces_3887 rootBox 0 (mulMask 10 H3887 T3887) (initML H3887) (initML T3887) pcut_42 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3887
