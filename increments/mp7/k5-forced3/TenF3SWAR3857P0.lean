import TenF3SWAR3857Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3857

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (4, false), (5, false), (9, true)]) 7
      (walkP (mulMask 10 H3857 T3857) [(0, false), (0, true), (1, true), (3, true), (4, false), (5, false), (9, true)])
      (walkML (initML H3857) [(0, false), (0, true), (1, true), (3, true), (4, false), (5, false), (9, true)])
      (walkML (initML T3857) [(0, false), (0, true), (1, true), (3, true), (4, false), (5, false), (9, true)]) 0 true ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_2 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (4, true), (0, true)]) 6
      (walkP (mulMask 10 H3857 T3857) [(0, false), (0, true), (1, true), (3, true), (4, true), (0, true)])
      (walkML (initML H3857) [(0, false), (0, true), (1, true), (3, true), (4, true), (0, true)])
      (walkML (initML T3857) [(0, false), (0, true), (1, true), (3, true), (4, true), (0, true)]) 1 true ptree_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_4 :
    checkCutNonHoles allOrds_3857 faces_3857 (walkB rootBox [(0, false), (0, true), (1, true)]) 3
      (walkP (mulMask 10 H3857 T3857) [(0, false), (0, true), (1, true)])
      (walkML (initML H3857) [(0, false), (0, true), (1, true)])
      (walkML (initML T3857) [(0, false), (0, true), (1, true)]) pcut_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_6 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, false), (3, true), (7, false)]) 4
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, false), (3, true), (7, false)])
      (walkML (initML H3857) [(0, true), (1, false), (3, true), (7, false)])
      (walkML (initML T3857) [(0, true), (1, false), (3, true), (7, false)]) 6 true ptree_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_8 :
    checkCutNonHoles allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, false), (3, true), (7, true)]) 4
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, false), (3, true), (7, true)])
      (walkML (initML H3857) [(0, true), (1, false), (3, true), (7, true)])
      (walkML (initML T3857) [(0, true), (1, false), (3, true), (7, true)]) pcut_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, false), (7, false), (2, false)]) 7
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false), (6, false), (7, false), (2, false)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false), (6, false), (7, false), (2, false)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false), (6, false), (7, false), (2, false)]) 9 false ptree_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_12 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (0, false), (3, true)]) 8
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (0, false), (3, true)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (0, false), (3, true)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (0, false), (3, true)]) 0 false ptree_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_14 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true), (6, false), (7, false), (2, true), (2, true), (2, true), (3, true), (4, false), (4, false), (5, true), (7, false), (7, false), (8, true), (9, true), (0, true), (8, true)]) 26
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true), (6, false), (7, false), (2, true), (2, true), (2, true), (3, true), (4, false), (4, false), (5, true), (7, false), (7, false), (8, true), (9, true), (0, true), (8, true)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true), (6, false), (7, false), (2, true), (2, true), (2, true), (3, true), (4, false), (4, false), (5, true), (7, false), (7, false), (8, true), (9, true), (0, true), (8, true)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true), (6, false), (7, false), (2, true), (2, true), (2, true), (3, true), (4, false), (4, false), (5, true), (7, false), (7, false), (8, true), (9, true), (0, true), (8, true)]) 1 true ptree_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_16 :
    checkCutNonHoles allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true), (6, false)]) 12
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true), (6, false)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true), (6, false)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true), (6, false)]) pcut_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_18 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false)]) 8
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false)]) 1 true ptree_18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_20 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true), (1, false), (2, true), (3, true), (4, false), (5, false), (7, false), (9, true)]) 33
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true), (1, false), (2, true), (3, true), (4, false), (5, false), (7, false), (9, true)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true), (1, false), (2, true), (3, true), (4, false), (5, false), (7, false), (9, true)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true), (1, false), (2, true), (3, true), (4, false), (5, false), (7, false), (9, true)]) 6 true ptree_20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_22 :
    checkCutNonHoles allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true), (1, true)]) 27
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true), (1, true)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true), (1, true)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true), (1, true)]) pcut_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_24 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false)]) 9
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false)]) 0 true ptree_24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_26 :
    checkCutNonHoles allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true)]) 8
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true)]) pcut_26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_28 :
    checkCutNonHoles allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, false)]) 5
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false), (6, false)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false), (6, false)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false), (6, false)]) pcut_28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_30 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, true), (0, true), (6, true), (9, true), (1, false), (3, false)]) 9
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, true), (0, true), (6, true), (9, true), (1, false), (3, false)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, true), (0, true), (6, true), (9, true), (1, false), (3, false)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, true), (0, true), (6, true), (9, true), (1, false), (3, false)]) 1 false ptree_30 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_32 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, true)]) 4
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, true)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, true)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, true)]) 0 false ptree_32 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_34 :
    checkCutNonHoles allOrds_3857 faces_3857 (walkB rootBox [(0, true)]) 1
      (walkP (mulMask 10 H3857 T3857) [(0, true)])
      (walkML (initML H3857) [(0, true)])
      (walkML (initML T3857) [(0, true)]) pcut_34 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3857
