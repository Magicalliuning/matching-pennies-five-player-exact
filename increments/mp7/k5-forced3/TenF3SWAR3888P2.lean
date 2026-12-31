import TenF3SWAR3888Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3888

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_2 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, false)]) 6
      (walkP (mulMask 10 H3888 T3888) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, false)])
      (walkML (initML H3888) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, false)])
      (walkML (initML T3888) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, false)]) 3 false ptree_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_5 :
    checkCutNonHoles allOrds_3888 faces_3888 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true)]) 8
      (walkP (mulMask 10 H3888 T3888) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true)])
      (walkML (initML H3888) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true)])
      (walkML (initML T3888) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true)]) pcut_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_8 :
    checkCutNonHoles allOrds_3888 faces_3888 (walkB rootBox [(0, false), (0, true)]) 2
      (walkP (mulMask 10 H3888 T3888) [(0, false), (0, true)])
      (walkML (initML H3888) [(0, false), (0, true)])
      (walkML (initML T3888) [(0, false), (0, true)]) pcut_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_11 :
    checkCutNonHoles allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, false), (3, true), (7, true)]) 4
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, false), (3, true), (7, true)])
      (walkML (initML H3888) [(0, true), (1, false), (3, true), (7, true)])
      (walkML (initML T3888) [(0, true), (1, false), (3, true), (7, true)]) pcut_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_14 :
    checkCutNonHoles allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, false), (9, false), (3, true)]) 6
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, false), (9, false), (3, true)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, false), (9, false), (3, true)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, false), (9, false), (3, true)]) pcut_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_17 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, false), (9, true), (8, true), (4, true)]) 7
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, false), (9, true), (8, true), (4, true)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, false), (9, true), (8, true), (4, true)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, false), (9, true), (8, true), (4, true)]) 7 false ptree_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_20 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false), (2, true), (4, true), (7, false), (8, false), (9, false)]) 21
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false), (2, true), (4, true), (7, false), (8, false), (9, false)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false), (2, true), (4, true), (7, false), (8, false), (9, false)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false), (2, true), (4, true), (7, false), (8, false), (9, false)]) 0 false ptree_20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_23 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true)]) 7
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true)]) 1 true ptree_23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_26 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (9, false), (0, false), (5, false), (7, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, false), (2, true), (3, true), (5, false), (7, false)]) 28
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (9, false), (0, false), (5, false), (7, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, false), (2, true), (3, true), (5, false), (7, false)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (9, false), (0, false), (5, false), (7, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, false), (2, true), (3, true), (5, false), (7, false)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (9, false), (0, false), (5, false), (7, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, false), (2, true), (3, true), (5, false), (7, false)]) 8 false ptree_26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_29 :
    checkCutNonHoles allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (9, false), (0, false), (5, false), (7, false), (9, false), (1, false), (3, true), (4, true), (7, false)]) 19
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (9, false), (0, false), (5, false), (7, false), (9, false), (1, false), (3, true), (4, true), (7, false)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (9, false), (0, false), (5, false), (7, false), (9, false), (1, false), (3, true), (4, true), (7, false)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (9, false), (0, false), (5, false), (7, false), (9, false), (1, false), (3, true), (4, true), (7, false)]) pcut_29 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_32 :
    checkCutNonHoles allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false)]) 6
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false)]) pcut_32 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_35 :
    checkCutNonHoles allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true)]) 2
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true)])
      (walkML (initML H3888) [(0, true), (1, true)])
      (walkML (initML T3888) [(0, true), (1, true)]) pcut_35 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3888
