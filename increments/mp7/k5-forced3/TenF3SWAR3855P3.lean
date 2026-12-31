import TenF3SWAR3855Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3855

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_3 :
    checkCutNonHoles allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true), (1, true), (3, true), (2, true)]) 10
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true), (1, true), (3, true), (2, true)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true), (1, true), (3, true), (2, true)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true), (1, true), (3, true), (2, true)]) pcut_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_7 :
    checkCutNonHoles allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, false), (3, true), (2, true)]) 10
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, false), (3, true), (2, true)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, false), (3, true), (2, true)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, false), (3, true), (2, true)]) pcut_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_11 :
    checkCutNonHoles allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true), (4, false)]) 13
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true), (4, false)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true), (4, false)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true), (4, false)]) pcut_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_15 :
    checkCutNonHoles allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, false)]) 8
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, false)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, false)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, false)]) pcut_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_19 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true), (3, true), (0, true), (2, true), (2, true)]) 11
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true), (3, true), (0, true), (2, true), (2, true)])
      (walkML (initML H3855) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true), (3, true), (0, true), (2, true), (2, true)])
      (walkML (initML T3855) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true), (3, true), (0, true), (2, true), (2, true)]) 2 true ptree_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_23 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, false), (3, true), (7, false)]) 4
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, false), (3, true), (7, false)])
      (walkML (initML H3855) [(0, true), (1, false), (3, true), (7, false)])
      (walkML (initML T3855) [(0, true), (1, false), (3, true), (7, false)]) 6 true ptree_23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_27 :
    checkCutNonHoles allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, false), (3, true), (7, true), (0, true)]) 5
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, false), (3, true), (7, true), (0, true)])
      (walkML (initML H3855) [(0, true), (1, false), (3, true), (7, true), (0, true)])
      (walkML (initML T3855) [(0, true), (1, false), (3, true), (7, true), (0, true)]) pcut_27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_31 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, false)]) 5
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, false)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, false)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, false)]) 7 true ptree_31 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_35 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (5, false)]) 7
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (5, false)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (5, false)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (5, false)]) 4 false ptree_35 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_39 :
    checkCutNonHoles allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true), (6, false)]) 12
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true), (6, false)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true), (6, false)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true), (6, false)]) pcut_39 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_43 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true), (1, false), (2, true), (3, true), (4, false), (5, false), (7, false), (9, true)]) 33
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true), (1, false), (2, true), (3, true), (4, false), (5, false), (7, false), (9, true)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true), (1, false), (2, true), (3, true), (4, false), (5, false), (7, false), (9, true)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true), (1, false), (2, true), (3, true), (4, false), (5, false), (7, false), (9, true)]) 6 true ptree_43 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_47 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false)]) 9
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false)]) 0 true ptree_47 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_51 :
    checkCutNonHoles allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true)]) 6
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true)]) pcut_51 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_55 :
    checkCutNonHoles allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true), (0, true), (1, false), (3, false), (1, false), (3, false)]) 11
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true), (0, true), (1, false), (3, false), (1, false), (3, false)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true), (0, true), (1, false), (3, false), (1, false), (3, false)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true), (0, true), (1, false), (3, false), (1, false), (3, false)]) pcut_55 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_59 :
    checkCutNonHoles allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false)]) 4
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false)]) pcut_59 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3855
