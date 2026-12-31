import TenF3SWAR3760Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3760

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, false), (3, false), (6, false), (4, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, false), (1, true), (2, true), (7, true), (8, true), (9, true), (4, true), (1, true), (5, false), (7, true), (8, true), (9, true), (3, false), (4, false), (0, false), (1, true), (2, true), (5, false), (7, true), (8, true), (9, true), (6, false), (0, false)]) 35
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, false), (3, false), (6, false), (4, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, false), (1, true), (2, true), (7, true), (8, true), (9, true), (4, true), (1, true), (5, false), (7, true), (8, true), (9, true), (3, false), (4, false), (0, false), (1, true), (2, true), (5, false), (7, true), (8, true), (9, true), (6, false), (0, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, false), (3, false), (6, false), (4, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, false), (1, true), (2, true), (7, true), (8, true), (9, true), (4, true), (1, true), (5, false), (7, true), (8, true), (9, true), (3, false), (4, false), (0, false), (1, true), (2, true), (5, false), (7, true), (8, true), (9, true), (6, false), (0, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, false), (3, false), (6, false), (4, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, false), (1, true), (2, true), (7, true), (8, true), (9, true), (4, true), (1, true), (5, false), (7, true), (8, true), (9, true), (3, false), (4, false), (0, false), (1, true), (2, true), (5, false), (7, true), (8, true), (9, true), (6, false), (0, false)]) 0 false ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_4 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, false)]) 6
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, false)]) 1 true ptree_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, false), (2, false)]) 9
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, false), (2, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, false), (2, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, false), (2, false)]) 9 true ptree_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_12 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false), (1, true)]) 10
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false), (1, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false), (1, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false), (1, true)]) pcut_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_16 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, true)]) 10
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, true)]) 2 false ptree_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_20 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false)]) 7
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false)]) pcut_20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_24 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (1, true), (2, true), (6, false), (3, false), (7, false), (9, false), (4, true), (2, true)]) 23
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (1, true), (2, true), (6, false), (3, false), (7, false), (9, false), (4, true), (2, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (1, true), (2, true), (6, false), (3, false), (7, false), (9, false), (4, true), (2, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (1, true), (2, true), (6, false), (3, false), (7, false), (9, false), (4, true), (2, true)]) 5 true ptree_24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_28 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true)]) 8
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true)]) pcut_28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_32 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (9, false), (2, true)]) 9
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (9, false), (2, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (9, false), (2, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (9, false), (2, true)]) 2 true ptree_32 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_36 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, false), (2, true)]) 9
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, false), (2, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, false), (2, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, false), (2, true)]) pcut_36 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_40 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, true), (9, false)]) 10
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, true), (9, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, true), (9, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, true), (9, false)]) 2 true ptree_40 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_44 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false)]) 7
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false)]) pcut_44 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_48 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (1, true), (2, true)]) 9
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (1, true), (2, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (1, true), (2, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (1, true), (2, true)]) 9 true ptree_48 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_52 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true)]) 7
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true)]) 9 true ptree_52 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_56 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false)]) 4
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false)]) pcut_56 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_60 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (6, false), (3, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (6, false), (3, false), (7, false), (9, false), (8, true), (0, false), (1, true), (1, true), (2, true), (2, true), (3, false), (3, false), (4, false), (5, false), (8, false), (1, true), (2, true), (6, false), (6, false), (6, false), (3, false), (7, false), (7, false)]) 49
      (walkP (mulMask 10 H3760 T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (6, false), (3, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (6, false), (3, false), (7, false), (9, false), (8, true), (0, false), (1, true), (1, true), (2, true), (2, true), (3, false), (3, false), (4, false), (5, false), (8, false), (1, true), (2, true), (6, false), (6, false), (6, false), (3, false), (7, false), (7, false)])
      (walkML (initML H3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (6, false), (3, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (6, false), (3, false), (7, false), (9, false), (8, true), (0, false), (1, true), (1, true), (2, true), (2, true), (3, false), (3, false), (4, false), (5, false), (8, false), (1, true), (2, true), (6, false), (6, false), (6, false), (3, false), (7, false), (7, false)])
      (walkML (initML T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (6, false), (3, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (6, false), (3, false), (7, false), (9, false), (8, true), (0, false), (1, true), (1, true), (2, true), (2, true), (3, false), (3, false), (4, false), (5, false), (8, false), (1, true), (2, true), (6, false), (6, false), (6, false), (3, false), (7, false), (7, false)]) 7 false ptree_60 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_64 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false)]) 9
      (walkP (mulMask 10 H3760 T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false)])
      (walkML (initML H3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false)])
      (walkML (initML T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false)]) pcut_64 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_68 :
    checkCutNonHoles allOrds_3760 faces_3760 (walkB rootBox [(0, false)]) 1
      (walkP (mulMask 10 H3760 T3760) [(0, false)])
      (walkML (initML H3760) [(0, false)])
      (walkML (initML T3760) [(0, false)]) pcut_68 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3760
