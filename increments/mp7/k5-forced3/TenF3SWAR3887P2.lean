import TenF3SWAR3887Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3887

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_2 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, false)]) 6
      (walkP (mulMask 10 H3887 T3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, false)])
      (walkML (initML H3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, false)])
      (walkML (initML T3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, false)]) 3 false ptree_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_5 :
    checkCutNonHoles allOrds_3887 faces_3887 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (5, false), (4, false)]) 12
      (walkP (mulMask 10 H3887 T3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (5, false), (4, false)])
      (walkML (initML H3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (5, false), (4, false)])
      (walkML (initML T3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (5, false), (4, false)]) pcut_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_8 :
    checkCutNonHoles allOrds_3887 faces_3887 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true)]) 6
      (walkP (mulMask 10 H3887 T3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true)])
      (walkML (initML H3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true)])
      (walkML (initML T3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true)]) pcut_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_11 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, false), (3, false)]) 3
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, false), (3, false)])
      (walkML (initML H3887) [(0, true), (1, false), (3, false)])
      (walkML (initML T3887) [(0, true), (1, false), (3, false)]) 1 true ptree_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_14 :
    checkCutNonHoles allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, false), (3, true), (1, true), (3, true)]) 5
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, false), (3, true), (1, true), (3, true)])
      (walkML (initML H3887) [(0, true), (1, false), (3, true), (1, true), (3, true)])
      (walkML (initML T3887) [(0, true), (1, false), (3, true), (1, true), (3, true)]) pcut_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_17 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, false), (9, true), (8, true), (4, true), (7, true), (7, false)]) 9
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, false), (9, true), (8, true), (4, true), (7, true), (7, false)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, false), (9, true), (8, true), (4, true), (7, true), (7, false)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, false), (9, true), (8, true), (4, true), (7, true), (7, false)]) 9 false ptree_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_20 :
    checkCutNonHoles allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, false), (9, true)]) 5
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, false), (9, true)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, false), (9, true)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, false), (9, true)]) pcut_20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_23 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true), (6, false), (0, false), (8, false), (5, true), (9, false), (1, false), (2, true), (4, true), (7, false), (9, false), (0, true), (4, true), (7, false)]) 22
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true), (6, false), (0, false), (8, false), (5, true), (9, false), (1, false), (2, true), (4, true), (7, false), (9, false), (0, true), (4, true), (7, false)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true), (6, false), (0, false), (8, false), (5, true), (9, false), (1, false), (2, true), (4, true), (7, false), (9, false), (0, true), (4, true), (7, false)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true), (6, false), (0, false), (8, false), (5, true), (9, false), (1, false), (2, true), (4, true), (7, false), (9, false), (0, true), (4, true), (7, false)]) 1 false ptree_23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_26 :
    checkCutNonHoles allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true), (6, false)]) 10
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true), (6, false)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true), (6, false)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true), (6, false)]) pcut_26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_29 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, false), (9, false), (4, true), (6, true)]) 11
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, false), (9, false), (4, true), (6, true)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, false), (9, false), (4, true), (6, true)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, false), (9, false), (4, true), (6, true)]) 5 false ptree_29 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_32 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false), (8, false), (9, false), (9, false), (7, false), (2, true), (1, false), (4, true), (9, false), (0, true), (4, true), (7, false), (1, true), (2, true), (3, true), (5, false), (8, false), (9, false), (6, true), (0, false), (1, false), (6, false), (2, true), (2, true), (3, true), (3, true), (4, true), (4, true), (5, false), (7, false), (7, false), (7, false), (8, false), (2, true), (3, true), (4, true), (8, false), (8, false)]) 48
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false), (8, false), (9, false), (9, false), (7, false), (2, true), (1, false), (4, true), (9, false), (0, true), (4, true), (7, false), (1, true), (2, true), (3, true), (5, false), (8, false), (9, false), (6, true), (0, false), (1, false), (6, false), (2, true), (2, true), (3, true), (3, true), (4, true), (4, true), (5, false), (7, false), (7, false), (7, false), (8, false), (2, true), (3, true), (4, true), (8, false), (8, false)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false), (8, false), (9, false), (9, false), (7, false), (2, true), (1, false), (4, true), (9, false), (0, true), (4, true), (7, false), (1, true), (2, true), (3, true), (5, false), (8, false), (9, false), (6, true), (0, false), (1, false), (6, false), (2, true), (2, true), (3, true), (3, true), (4, true), (4, true), (5, false), (7, false), (7, false), (7, false), (8, false), (2, true), (3, true), (4, true), (8, false), (8, false)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false), (8, false), (9, false), (9, false), (7, false), (2, true), (1, false), (4, true), (9, false), (0, true), (4, true), (7, false), (1, true), (2, true), (3, true), (5, false), (8, false), (9, false), (6, true), (0, false), (1, false), (6, false), (2, true), (2, true), (3, true), (3, true), (4, true), (4, true), (5, false), (7, false), (7, false), (7, false), (8, false), (2, true), (3, true), (4, true), (8, false), (8, false)]) 9 false ptree_32 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_35 :
    checkCutNonHoles allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false)]) 11
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false)]) pcut_35 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_38 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true)]) 4
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true)]) 3 false ptree_38 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_41 :
    checkCutNonHoles allOrds_3887 faces_3887 (walkB rootBox [(0, false)]) 1
      (walkP (mulMask 10 H3887 T3887) [(0, false)])
      (walkML (initML H3887) [(0, false)])
      (walkML (initML T3887) [(0, false)]) pcut_41 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3887
