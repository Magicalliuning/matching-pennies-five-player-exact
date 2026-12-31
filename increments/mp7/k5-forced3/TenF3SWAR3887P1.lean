import TenF3SWAR3887Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3887

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true)]) 7
      (walkP (mulMask 10 H3887 T3887) [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true)])
      (walkML (initML H3887) [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true)])
      (walkML (initML T3887) [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true)]) 1 false ptree_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_4 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (5, false), (4, false), (8, false), (4, true), (6, true), (9, true), (5, true)]) 17
      (walkP (mulMask 10 H3887 T3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (5, false), (4, false), (8, false), (4, true), (6, true), (9, true), (5, true)])
      (walkML (initML H3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (5, false), (4, false), (8, false), (4, true), (6, true), (9, true), (5, true)])
      (walkML (initML T3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (5, false), (4, false), (8, false), (4, true), (6, true), (9, true), (5, true)]) 8 true ptree_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_7 :
    checkCutNonHoles allOrds_3887 faces_3887 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true)]) 8
      (walkP (mulMask 10 H3887 T3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true)])
      (walkML (initML H3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true)])
      (walkML (initML T3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true)]) pcut_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_10 :
    checkCutNonHoles allOrds_3887 faces_3887 (walkB rootBox [(0, false), (0, true)]) 2
      (walkP (mulMask 10 H3887 T3887) [(0, false), (0, true)])
      (walkML (initML H3887) [(0, false), (0, true)])
      (walkML (initML T3887) [(0, false), (0, true)]) pcut_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_13 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, false), (3, true), (1, true), (3, true)]) 5
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, false), (3, true), (1, true), (3, true)])
      (walkML (initML H3887) [(0, true), (1, false), (3, true), (1, true), (3, true)])
      (walkML (initML T3887) [(0, true), (1, false), (3, true), (1, true), (3, true)]) 6 false ptree_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_16 :
    checkCutNonHoles allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, false), (9, false), (3, true)]) 6
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, false), (9, false), (3, true)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, false), (9, false), (3, true)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, false), (9, false), (3, true)]) pcut_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_19 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, false), (9, true)]) 5
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, false), (9, true)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, false), (9, true)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, false), (9, true)]) 8 false ptree_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_22 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true), (6, false), (0, false), (8, false), (5, true), (9, false), (1, false), (2, true), (4, true), (7, false), (9, false), (0, true), (4, true), (7, false), (1, true), (2, true), (3, true), (5, true), (8, false), (9, false)]) 28
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true), (6, false), (0, false), (8, false), (5, true), (9, false), (1, false), (2, true), (4, true), (7, false), (9, false), (0, true), (4, true), (7, false), (1, true), (2, true), (3, true), (5, true), (8, false), (9, false)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true), (6, false), (0, false), (8, false), (5, true), (9, false), (1, false), (2, true), (4, true), (7, false), (9, false), (0, true), (4, true), (7, false), (1, true), (2, true), (3, true), (5, true), (8, false), (9, false)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true), (6, false), (0, false), (8, false), (5, true), (9, false), (1, false), (2, true), (4, true), (7, false), (9, false), (0, true), (4, true), (7, false), (1, true), (2, true), (3, true), (5, true), (8, false), (9, false)]) 6 true ptree_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_25 :
    checkCutNonHoles allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true), (6, false), (0, false), (8, false), (5, true), (9, false), (1, false)]) 15
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true), (6, false), (0, false), (8, false), (5, true), (9, false), (1, false)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true), (6, false), (0, false), (8, false), (5, true), (9, false), (1, false)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true), (6, false), (0, false), (8, false), (5, true), (9, false), (1, false)]) pcut_25 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_28 :
    checkCutNonHoles allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, false)]) 7
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, false)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, false)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, false)]) pcut_28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_31 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false), (8, false), (9, false), (9, false), (7, false), (2, true), (1, false), (4, true), (9, false), (0, true), (4, true), (7, false), (1, false), (2, true), (3, true), (5, false), (8, false)]) 27
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false), (8, false), (9, false), (9, false), (7, false), (2, true), (1, false), (4, true), (9, false), (0, true), (4, true), (7, false), (1, false), (2, true), (3, true), (5, false), (8, false)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false), (8, false), (9, false), (9, false), (7, false), (2, true), (1, false), (4, true), (9, false), (0, true), (4, true), (7, false), (1, false), (2, true), (3, true), (5, false), (8, false)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false), (8, false), (9, false), (9, false), (7, false), (2, true), (1, false), (4, true), (9, false), (0, true), (4, true), (7, false), (1, false), (2, true), (3, true), (5, false), (8, false)]) 9 false ptree_31 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_34 :
    checkCutNonHoles allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false), (8, false), (9, false), (9, false), (7, false), (2, true), (1, false), (4, true), (9, false), (0, true)]) 20
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false), (8, false), (9, false), (9, false), (7, false), (2, true), (1, false), (4, true), (9, false), (0, true)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false), (8, false), (9, false), (9, false), (7, false), (2, true), (1, false), (4, true), (9, false), (0, true)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false), (8, false), (9, false), (9, false), (7, false), (2, true), (1, false), (4, true), (9, false), (0, true)]) pcut_34 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_37 :
    checkCutNonHoles allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true)]) 6
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true)]) pcut_37 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_40 :
    checkCutNonHoles allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, false)]) 2
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, false)])
      (walkML (initML H3887) [(0, true), (1, false)])
      (walkML (initML T3887) [(0, true), (1, false)]) pcut_40 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3887
