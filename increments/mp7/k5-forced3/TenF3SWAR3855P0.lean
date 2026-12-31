import TenF3SWAR3855Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3855

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, false), (0, true), (1, true), (3, true)]) 5
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, false), (0, true), (1, true), (3, true)])
      (walkML (initML H3855) [(0, false), (0, false), (0, true), (1, true), (3, true)])
      (walkML (initML T3855) [(0, false), (0, false), (0, true), (1, true), (3, true)]) 1 true ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_4 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, false)]) 5
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, false)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, false)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, false)]) 1 false ptree_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true), (4, false), (6, true), (8, false), (5, false), (4, true), (7, true), (9, true), (5, true), (8, true), (6, true), (7, true), (9, true)]) 24
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true), (4, false), (6, true), (8, false), (5, false), (4, true), (7, true), (9, true), (5, true), (8, true), (6, true), (7, true), (9, true)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true), (4, false), (6, true), (8, false), (5, false), (4, true), (7, true), (9, true), (5, true), (8, true), (6, true), (7, true), (9, true)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true), (4, false), (6, true), (8, false), (5, false), (4, true), (7, true), (9, true), (5, true), (8, true), (6, true), (7, true), (9, true)]) 4 false ptree_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_12 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true)]) 11
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true)]) 2 false ptree_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_16 :
    checkCutNonHoles allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, false)]) 6
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, false)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, false)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, false)]) pcut_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_20 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true), (3, true)]) 8
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true), (3, true)])
      (walkML (initML H3855) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true), (3, true)])
      (walkML (initML T3855) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true), (3, true)]) 0 false ptree_20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_24 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, false), (3, true), (7, true), (0, false), (1, true)]) 6
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, false), (3, true), (7, true), (0, false), (1, true)])
      (walkML (initML H3855) [(0, true), (1, false), (3, true), (7, true), (0, false), (1, true)])
      (walkML (initML T3855) [(0, true), (1, false), (3, true), (7, true), (0, false), (1, true)]) 3 true ptree_24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_28 :
    checkCutNonHoles allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, false), (3, true)]) 3
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, false), (3, true)])
      (walkML (initML H3855) [(0, true), (1, false), (3, true)])
      (walkML (initML T3855) [(0, true), (1, false), (3, true)]) pcut_28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_32 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (1, true), (2, true), (3, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false)]) 23
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (1, true), (2, true), (3, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (1, true), (2, true), (3, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (1, true), (2, true), (3, true), (7, true), (9, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false)]) 5 false ptree_32 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_36 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false)]) 6
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false)]) 5 true ptree_36 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_40 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false)]) 9
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false)]) 0 true ptree_40 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_44 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true), (1, true), (2, true), (3, true), (4, false), (5, false), (7, false), (9, true), (6, true), (0, false), (1, false), (6, false), (2, true), (2, true), (3, true), (3, true), (3, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true)]) 48
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true), (1, true), (2, true), (3, true), (4, false), (5, false), (7, false), (9, true), (6, true), (0, false), (1, false), (6, false), (2, true), (2, true), (3, true), (3, true), (3, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true), (1, true), (2, true), (3, true), (4, false), (5, false), (7, false), (9, true), (6, true), (0, false), (1, false), (6, false), (2, true), (2, true), (3, true), (3, true), (3, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true), (1, true), (2, true), (3, true), (4, false), (5, false), (7, false), (9, true), (6, true), (0, false), (1, false), (6, false), (2, true), (2, true), (3, true), (3, true), (3, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true)]) 2 true ptree_44 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_48 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true)]) 8
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true)]) 1 true ptree_48 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_52 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, true), (6, false), (7, true)]) 6
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, true), (6, false), (7, true)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, true), (6, false), (7, true)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, true), (6, false), (7, true)]) 8 true ptree_52 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_56 :
    checkCutNonHoles allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true), (0, true)]) 7
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true), (0, true)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true), (0, true)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true), (0, true)]) pcut_56 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_60 :
    checkCutNonHoles allOrds_3855 faces_3855 (walkB rootBox [(0, true)]) 1
      (walkP (mulMask 10 H3855 T3855) [(0, true)])
      (walkML (initML H3855) [(0, true)])
      (walkML (initML T3855) [(0, true)]) pcut_60 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3855
