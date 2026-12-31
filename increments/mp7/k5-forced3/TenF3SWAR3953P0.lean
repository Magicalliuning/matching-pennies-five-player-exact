import TenF3SWAR3953Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3953

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true), (3, true), (0, true), (2, true), (2, true), (2, true), (4, true)]) 13
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true), (3, true), (0, true), (2, true), (2, true), (2, true), (4, true)])
      (walkML (initML H3953) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true), (3, true), (0, true), (2, true), (2, true), (2, true), (4, true)])
      (walkML (initML T3953) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true), (3, true), (0, true), (2, true), (2, true), (2, true), (4, true)]) 4 true ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_2 :
    checkChild allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true)]) 7
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true)])
      (walkML (initML H3953) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true)])
      (walkML (initML T3953) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true)]) 3 false ptree_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_4 :
    checkChild allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, false), (3, true)]) 3
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, false), (3, true)])
      (walkML (initML H3953) [(0, true), (1, false), (3, true)])
      (walkML (initML T3953) [(0, true), (1, false), (3, true)]) 7 false ptree_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_6 :
    checkChild allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, false), (2, true), (0, true), (1, false), (3, true), (2, true), (1, false)]) 9
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, false), (2, true), (0, true), (1, false), (3, true), (2, true), (1, false)])
      (walkML (initML H3953) [(0, true), (1, true), (3, false), (2, true), (0, true), (1, false), (3, true), (2, true), (1, false)])
      (walkML (initML T3953) [(0, true), (1, true), (3, false), (2, true), (0, true), (1, false), (3, true), (2, true), (1, false)]) 2 true ptree_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8 :
    checkChild allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, false), (7, false)]) 6
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, true), (4, false), (6, false), (7, false)])
      (walkML (initML H3953) [(0, true), (1, true), (3, true), (4, false), (6, false), (7, false)])
      (walkML (initML T3953) [(0, true), (1, true), (3, true), (4, false), (6, false), (7, false)]) 2 true ptree_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_10 :
    checkCutNonHoles allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, false), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, true), (7, false), (8, true), (9, true), (1, false)]) 20
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, false), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, true), (7, false), (8, true), (9, true), (1, false)])
      (walkML (initML H3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, false), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, true), (7, false), (8, true), (9, true), (1, false)])
      (walkML (initML T3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, false), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, true), (7, false), (8, true), (9, true), (1, false)]) pcut_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_12 :
    checkChild allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, true), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, false), (7, false), (8, true), (9, true), (1, false), (2, true), (4, false), (7, false), (8, true), (9, true), (0, true), (1, false), (2, true), (3, true), (4, false)]) 30
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, true), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, false), (7, false), (8, true), (9, true), (1, false), (2, true), (4, false), (7, false), (8, true), (9, true), (0, true), (1, false), (2, true), (3, true), (4, false)])
      (walkML (initML H3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, true), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, false), (7, false), (8, true), (9, true), (1, false), (2, true), (4, false), (7, false), (8, true), (9, true), (0, true), (1, false), (2, true), (3, true), (4, false)])
      (walkML (initML T3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, true), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, false), (7, false), (8, true), (9, true), (1, false), (2, true), (4, false), (7, false), (8, true), (9, true), (0, true), (1, false), (2, true), (3, true), (4, false)]) 5 false ptree_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_14 :
    checkCutNonHoles allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, true), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, false), (7, false), (8, true), (9, true), (1, false)]) 20
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, true), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, false), (7, false), (8, true), (9, true), (1, false)])
      (walkML (initML H3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, true), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, false), (7, false), (8, true), (9, true), (1, false)])
      (walkML (initML T3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, true), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, false), (7, false), (8, true), (9, true), (1, false)]) pcut_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_16 :
    checkCutNonHoles allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, true)]) 8
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, true)])
      (walkML (initML H3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, true)])
      (walkML (initML T3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, true)]) pcut_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_18 :
    checkChild allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, true), (4, true), (6, false), (7, true)]) 6
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, true), (4, true), (6, false), (7, true)])
      (walkML (initML H3953) [(0, true), (1, true), (3, true), (4, true), (6, false), (7, true)])
      (walkML (initML T3953) [(0, true), (1, true), (3, true), (4, true), (6, false), (7, true)]) 8 true ptree_18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_20 :
    checkCutNonHoles allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true)]) 6
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true)])
      (walkML (initML H3953) [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true)])
      (walkML (initML T3953) [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true)]) pcut_20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_22 :
    checkCutNonHoles allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, true), (4, false)]) 4
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, true), (4, false)])
      (walkML (initML H3953) [(0, true), (1, true), (3, true), (4, false)])
      (walkML (initML T3953) [(0, true), (1, true), (3, true), (4, false)]) pcut_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_24 :
    checkChild allOrds_3953 faces_3953 (walkB rootBox []) 0
      (walkP (mulMask 10 H3953 T3953) [])
      (walkML (initML H3953) [])
      (walkML (initML T3953) []) 0 false ptree_24 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3953
