import TenF3SWAR3888Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3888

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true)]) 7
      (walkP (mulMask 10 H3888 T3888) [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true)])
      (walkML (initML H3888) [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true)])
      (walkML (initML T3888) [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true)]) 1 false ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_3 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, false)]) 8
      (walkP (mulMask 10 H3888 T3888) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, false)])
      (walkML (initML H3888) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, false)])
      (walkML (initML T3888) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, false)]) 3 true ptree_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_6 :
    checkCutNonHoles allOrds_3888 faces_3888 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true)]) 6
      (walkP (mulMask 10 H3888 T3888) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true)])
      (walkML (initML H3888) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true)])
      (walkML (initML T3888) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true)]) pcut_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, false), (3, true), (7, false)]) 4
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, false), (3, true), (7, false)])
      (walkML (initML H3888) [(0, true), (1, false), (3, true), (7, false)])
      (walkML (initML T3888) [(0, true), (1, false), (3, true), (7, false)]) 6 true ptree_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_12 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, false)]) 2
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, false)])
      (walkML (initML H3888) [(0, true), (1, false)])
      (walkML (initML T3888) [(0, true), (1, false)]) 3 false ptree_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_15 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, false), (9, true), (8, true), (4, true), (7, true), (7, false)]) 9
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, false), (9, true), (8, true), (4, true), (7, true), (7, false)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, false), (9, true), (8, true), (4, true), (7, true), (7, false)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, false), (9, true), (8, true), (4, true), (7, true), (7, false)]) 9 false ptree_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_18 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, false), (9, true)]) 5
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, false), (9, true)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, false), (9, true)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, false), (9, true)]) 8 false ptree_18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_21 :
    checkCutNonHoles allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false)]) 16
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false)]) pcut_21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_24 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, false)]) 9
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, false)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, false)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, false)]) 6 false ptree_24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_27 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (9, false), (0, false), (5, false), (7, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, false), (8, false), (9, false), (6, true), (0, false), (1, false), (6, false), (2, true), (2, true), (3, true), (3, true), (4, true), (4, true), (5, false), (7, false), (8, false), (2, true), (3, true), (4, true)]) 46
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (9, false), (0, false), (5, false), (7, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, false), (8, false), (9, false), (6, true), (0, false), (1, false), (6, false), (2, true), (2, true), (3, true), (3, true), (4, true), (4, true), (5, false), (7, false), (8, false), (2, true), (3, true), (4, true)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (9, false), (0, false), (5, false), (7, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, false), (8, false), (9, false), (6, true), (0, false), (1, false), (6, false), (2, true), (2, true), (3, true), (3, true), (4, true), (4, true), (5, false), (7, false), (8, false), (2, true), (3, true), (4, true)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (9, false), (0, false), (5, false), (7, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, false), (8, false), (9, false), (6, true), (0, false), (1, false), (6, false), (2, true), (2, true), (3, true), (3, true), (4, true), (4, true), (5, false), (7, false), (8, false), (2, true), (3, true), (4, true)]) 7 false ptree_27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_30 :
    checkCutNonHoles allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false)]) 10
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false)]) pcut_30 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_33 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, true)]) 4
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, true)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, true)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, true)]) 7 true ptree_33 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_36 :
    checkCutNonHoles allOrds_3888 faces_3888 (walkB rootBox [(0, false)]) 1
      (walkP (mulMask 10 H3888 T3888) [(0, false)])
      (walkML (initML H3888) [(0, false)])
      (walkML (initML T3888) [(0, false)]) pcut_36 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3888
