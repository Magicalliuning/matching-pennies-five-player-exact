import TenF3SWAR515Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR515

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_2 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (8, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (4, true), (5, false)]) 24
      (walkP (mulMask 10 H515 T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (8, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (4, true), (5, false)])
      (walkML (initML H515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (8, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (4, true), (5, false)])
      (walkML (initML T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (8, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (4, true), (5, false)]) pcut_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_6 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true)]) 8
      (walkP (mulMask 10 H515 T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true)])
      (walkML (initML H515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true)])
      (walkML (initML T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true)]) 7 true ptree_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_10 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, false), (0, false), (1, true)]) 4
      (walkP (mulMask 10 H515 T515) [(0, false), (1, false), (0, false), (1, true)])
      (walkML (initML H515) [(0, false), (1, false), (0, false), (1, true)])
      (walkML (initML T515) [(0, false), (1, false), (0, false), (1, true)]) pcut_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_14 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false), (9, false)]) 9
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false), (9, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false), (9, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false), (9, false)]) 2 true ptree_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_18 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false), (9, true), (0, false), (9, true)]) 12
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false), (9, true), (0, false), (9, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false), (9, true), (0, false), (9, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false), (9, true), (0, false), (9, true)]) 3 false ptree_18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_22 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false)]) 9
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false)]) 9 false ptree_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_26 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true), (4, true), (5, false), (8, true), (1, false), (3, true), (5, false), (8, false), (4, true), (6, false), (2, false), (0, false), (5, false), (6, false), (7, true), (9, true), (1, true), (2, true), (0, false), (3, true), (4, true), (5, false)]) 29
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true), (4, true), (5, false), (8, true), (1, false), (3, true), (5, false), (8, false), (4, true), (6, false), (2, false), (0, false), (5, false), (6, false), (7, true), (9, true), (1, true), (2, true), (0, false), (3, true), (4, true), (5, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true), (4, true), (5, false), (8, true), (1, false), (3, true), (5, false), (8, false), (4, true), (6, false), (2, false), (0, false), (5, false), (6, false), (7, true), (9, true), (1, true), (2, true), (0, false), (3, true), (4, true), (5, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true), (4, true), (5, false), (8, true), (1, false), (3, true), (5, false), (8, false), (4, true), (6, false), (2, false), (0, false), (5, false), (6, false), (7, true), (9, true), (1, true), (2, true), (0, false), (3, true), (4, true), (5, false)]) 6 false ptree_26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_30 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (1, false), (8, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (4, true)]) 23
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (1, false), (8, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (4, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (1, false), (8, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (4, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (1, false), (8, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (4, true)]) 5 false ptree_30 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_34 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, false), (8, true), (2, false), (1, false), (3, true), (4, false), (7, false), (8, false), (0, false), (4, false), (5, true), (6, true), (7, false), (9, true), (1, true), (2, true), (0, false), (3, true)]) 27
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, false), (8, true), (2, false), (1, false), (3, true), (4, false), (7, false), (8, false), (0, false), (4, false), (5, true), (6, true), (7, false), (9, true), (1, true), (2, true), (0, false), (3, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, false), (8, true), (2, false), (1, false), (3, true), (4, false), (7, false), (8, false), (0, false), (4, false), (5, true), (6, true), (7, false), (9, true), (1, true), (2, true), (0, false), (3, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, false), (8, true), (2, false), (1, false), (3, true), (4, false), (7, false), (8, false), (0, false), (4, false), (5, true), (6, true), (7, false), (9, true), (1, true), (2, true), (0, false), (3, true)]) 4 false ptree_34 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_38 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true), (9, false), (8, false), (3, false), (7, true), (1, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (6, true), (8, false), (1, true)]) 24
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true), (9, false), (8, false), (3, false), (7, true), (1, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (6, true), (8, false), (1, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true), (9, false), (8, false), (3, false), (7, true), (1, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (6, true), (8, false), (1, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true), (9, false), (8, false), (3, false), (7, true), (1, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (6, true), (8, false), (1, true)]) pcut_38 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_42 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true)]) 9
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true)]) pcut_42 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_46 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false), (7, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (8, false), (1, true), (5, true), (4, true), (0, false), (2, true), (3, false), (6, true), (7, false), (8, false), (9, true), (0, false), (0, false), (1, false), (4, false), (9, false), (2, true), (2, true), (2, true), (3, false), (3, false), (5, true), (5, true), (5, true), (6, true)]) 47
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false), (7, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (8, false), (1, true), (5, true), (4, true), (0, false), (2, true), (3, false), (6, true), (7, false), (8, false), (9, true), (0, false), (0, false), (1, false), (4, false), (9, false), (2, true), (2, true), (2, true), (3, false), (3, false), (5, true), (5, true), (5, true), (6, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false), (7, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (8, false), (1, true), (5, true), (4, true), (0, false), (2, true), (3, false), (6, true), (7, false), (8, false), (9, true), (0, false), (0, false), (1, false), (4, false), (9, false), (2, true), (2, true), (2, true), (3, false), (3, false), (5, true), (5, true), (5, true), (6, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false), (7, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (8, false), (1, true), (5, true), (4, true), (0, false), (2, true), (3, false), (6, true), (7, false), (8, false), (9, true), (0, false), (0, false), (1, false), (4, false), (9, false), (2, true), (2, true), (2, true), (3, false), (3, false), (5, true), (5, true), (5, true), (6, true)]) 6 true ptree_46 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_50 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true)]) 11
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true)]) 9 true ptree_50 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_54 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, false)]) 7
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, false)]) 3 false ptree_54 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_58 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true), (4, true), (1, false), (5, false), (8, false)]) 13
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true), (4, true), (1, false), (5, false), (8, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true), (4, true), (1, false), (5, false), (8, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true), (4, true), (1, false), (5, false), (8, false)]) pcut_58 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_62 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true), (7, false), (5, true), (2, false), (1, false), (4, false), (8, false), (3, false), (0, false), (4, false), (4, false), (5, true), (6, true), (7, false), (7, false), (9, true), (1, true)]) 24
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true), (7, false), (5, true), (2, false), (1, false), (4, false), (8, false), (3, false), (0, false), (4, false), (4, false), (5, true), (6, true), (7, false), (7, false), (9, true), (1, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true), (7, false), (5, true), (2, false), (1, false), (4, false), (8, false), (3, false), (0, false), (4, false), (4, false), (5, true), (6, true), (7, false), (7, false), (9, true), (1, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true), (7, false), (5, true), (2, false), (1, false), (4, false), (8, false), (3, false), (0, false), (4, false), (4, false), (5, true), (6, true), (7, false), (7, false), (9, true), (1, true)]) pcut_62 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_66 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true)]) 4
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true)]) 0 true ptree_66 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR515
