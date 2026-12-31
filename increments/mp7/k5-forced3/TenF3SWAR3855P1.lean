import TenF3SWAR3855Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3855

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true), (1, false), (3, true)]) 9
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true), (1, false), (3, true)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true), (1, false), (3, true)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true), (1, false), (3, true)]) 2 true ptree_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_5 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, false), (3, true), (2, true)]) 8
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, false), (3, true), (2, true)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, false), (3, true), (2, true)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, false), (3, true), (2, true)]) 2 true ptree_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_9 :
    checkCutNonHoles allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true), (4, false), (6, true), (8, false), (5, false), (4, true), (7, true), (9, true), (5, true)]) 20
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true), (4, false), (6, true), (8, false), (5, false), (4, true), (7, true), (9, true), (5, true)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true), (4, false), (6, true), (8, false), (5, false), (4, true), (7, true), (9, true), (5, true)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true), (4, false), (6, true), (8, false), (5, false), (4, true), (7, true), (9, true), (5, true)]) pcut_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_13 :
    checkCutNonHoles allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true)]) 11
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true)]) pcut_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_17 :
    checkCutNonHoles allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, false)]) 5
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, false)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, false)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, false)]) pcut_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_21 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true)]) 6
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true)])
      (walkML (initML H3855) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true)])
      (walkML (initML T3855) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true)]) 1 false ptree_21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_25 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, false), (3, true), (7, true), (0, true), (3, false), (1, true), (7, true)]) 8
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, false), (3, true), (7, true), (0, true), (3, false), (1, true), (7, true)])
      (walkML (initML H3855) [(0, true), (1, false), (3, true), (7, true), (0, true), (3, false), (1, true), (7, true)])
      (walkML (initML T3855) [(0, true), (1, false), (3, true), (7, true), (0, true), (3, false), (1, true), (7, true)]) 3 false ptree_25 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_29 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, false), (7, false), (2, false)]) 7
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, false), (7, false), (2, false)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, false), (7, false), (2, false)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, false), (7, false), (2, false)]) 9 false ptree_29 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_33 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (1, true), (2, true), (3, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, true), (9, true)]) 22
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (1, true), (2, true), (3, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, true), (9, true)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (1, true), (2, true), (3, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, true), (9, true)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (1, true), (2, true), (3, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, true), (9, true)]) 4 true ptree_33 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_37 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true), (6, false), (7, false), (2, true), (2, true), (2, true), (3, true), (4, false), (4, false), (5, true), (7, false), (7, false), (8, true), (9, true), (0, true), (8, true), (1, true), (2, true)]) 28
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true), (6, false), (7, false), (2, true), (2, true), (2, true), (3, true), (4, false), (4, false), (5, true), (7, false), (7, false), (8, true), (9, true), (0, true), (8, true), (1, true), (2, true)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true), (6, false), (7, false), (2, true), (2, true), (2, true), (3, true), (4, false), (4, false), (5, true), (7, false), (7, false), (8, true), (9, true), (0, true), (8, true), (1, true), (2, true)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true), (6, false), (7, false), (2, true), (2, true), (2, true), (3, true), (4, false), (4, false), (5, true), (7, false), (7, false), (8, true), (9, true), (0, true), (8, true), (1, true), (2, true)]) 3 true ptree_37 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_41 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false)]) 8
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false)]) 1 true ptree_41 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_45 :
    checkCutNonHoles allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true), (1, true)]) 27
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true), (1, true)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true), (1, true)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true), (1, true)]) pcut_45 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_49 :
    checkCutNonHoles allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true)]) 8
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true)]) pcut_49 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_53 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true), (0, false)]) 7
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true), (0, false)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true), (0, false)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true), (0, false)]) 4 false ptree_53 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_57 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, true), (6, true)]) 5
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, true), (6, true)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, true), (6, true)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, true), (6, true)]) 9 false ptree_57 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_61 :
    checkCutNonHoles allOrds_3855 faces_3855 rootBox 0 (mulMask 10 H3855 T3855) (initML H3855) (initML T3855) pcut_61 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3855
