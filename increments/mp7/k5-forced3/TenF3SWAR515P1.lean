import TenF3SWAR515Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR515

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (8, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (4, true), (5, true), (0, false), (1, true), (2, true), (6, true), (8, true)]) 29
      (walkP (mulMask 10 H515 T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (8, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (4, true), (5, true), (0, false), (1, true), (2, true), (6, true), (8, true)])
      (walkML (initML H515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (8, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (4, true), (5, true), (0, false), (1, true), (2, true), (6, true), (8, true)])
      (walkML (initML T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (8, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (4, true), (5, true), (0, false), (1, true), (2, true), (6, true), (8, true)]) 9 true ptree_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_5 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false)]) 9
      (walkP (mulMask 10 H515 T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false)])
      (walkML (initML H515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false)])
      (walkML (initML T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false)]) 5 true ptree_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true)]) 5
      (walkP (mulMask 10 H515 T515) [(0, false), (1, false), (0, false), (1, true), (2, true)])
      (walkML (initML H515) [(0, false), (1, false), (0, false), (1, true), (2, true)])
      (walkML (initML T515) [(0, false), (1, false), (0, false), (1, true), (2, true)]) 9 false ptree_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_13 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false)]) 6
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false)]) 9 false ptree_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_17 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false)]) 7
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false)]) 0 true ptree_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_21 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false), (9, true), (0, false)]) 11
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false), (9, true), (0, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false), (9, true), (0, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false), (9, true), (0, false)]) pcut_21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_25 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, false)]) 5
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, false), (1, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, false), (1, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, false), (1, false)]) pcut_25 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_29 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true), (4, true)]) 9
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true), (4, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true), (4, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true), (4, true)]) pcut_29 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_33 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, false), (3, true)]) 10
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, false), (3, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, false), (3, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, false), (3, true)]) pcut_33 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_37 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true), (9, false), (8, false), (3, false), (7, true), (1, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (6, true), (8, false), (1, true), (5, true), (4, true), (0, false), (2, true), (3, false), (6, true), (7, true)]) 31
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true), (9, false), (8, false), (3, false), (7, true), (1, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (6, true), (8, false), (1, true), (5, true), (4, true), (0, false), (2, true), (3, false), (6, true), (7, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true), (9, false), (8, false), (3, false), (7, true), (1, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (6, true), (8, false), (1, true), (5, true), (4, true), (0, false), (2, true), (3, false), (6, true), (7, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true), (9, false), (8, false), (3, false), (7, true), (1, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (6, true), (8, false), (1, true), (5, true), (4, true), (0, false), (2, true), (3, false), (6, true), (7, true)]) 8 false ptree_37 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_41 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true)]) 10
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true)]) pcut_41 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_45 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false), (7, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (8, false), (1, true), (5, true), (4, false), (0, false), (2, true), (3, false), (6, true), (7, false), (8, false)]) 32
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false), (7, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (8, false), (1, true), (5, true), (4, false), (0, false), (2, true), (3, false), (6, true), (7, false), (8, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false), (7, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (8, false), (1, true), (5, true), (4, false), (0, false), (2, true), (3, false), (6, true), (7, false), (8, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false), (7, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (8, false), (1, true), (5, true), (4, false), (0, false), (2, true), (3, false), (6, true), (7, false), (8, false)]) 9 true ptree_45 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_49 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false)]) 15
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false)]) pcut_49 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_53 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true)]) 8
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true)]) pcut_53 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_57 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true), (4, true), (1, false), (5, false), (8, false), (3, false), (4, true), (5, false), (6, false), (0, false), (5, false), (7, true), (2, false), (6, false), (9, true), (1, true)]) 24
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true), (4, true), (1, false), (5, false), (8, false), (3, false), (4, true), (5, false), (6, false), (0, false), (5, false), (7, true), (2, false), (6, false), (9, true), (1, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true), (4, true), (1, false), (5, false), (8, false), (3, false), (4, true), (5, false), (6, false), (0, false), (5, false), (7, true), (2, false), (6, false), (9, true), (1, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true), (4, true), (1, false), (5, false), (8, false), (3, false), (4, true), (5, false), (6, false), (0, false), (5, false), (7, true), (2, false), (6, false), (9, true), (1, true)]) pcut_57 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_61 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true), (7, false), (5, true), (2, false), (1, false), (4, false), (8, false), (3, false), (0, false), (4, false), (4, false), (5, true), (6, true), (7, false), (7, false), (9, true), (1, true), (2, true), (0, false), (3, false), (4, false), (5, true), (6, true), (7, false), (9, true)]) 32
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true), (7, false), (5, true), (2, false), (1, false), (4, false), (8, false), (3, false), (0, false), (4, false), (4, false), (5, true), (6, true), (7, false), (7, false), (9, true), (1, true), (2, true), (0, false), (3, false), (4, false), (5, true), (6, true), (7, false), (9, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true), (7, false), (5, true), (2, false), (1, false), (4, false), (8, false), (3, false), (0, false), (4, false), (4, false), (5, true), (6, true), (7, false), (7, false), (9, true), (1, true), (2, true), (0, false), (3, false), (4, false), (5, true), (6, true), (7, false), (9, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true), (7, false), (5, true), (2, false), (1, false), (4, false), (8, false), (3, false), (0, false), (4, false), (4, false), (5, true), (6, true), (7, false), (7, false), (9, true), (1, true), (2, true), (0, false), (3, false), (4, false), (5, true), (6, true), (7, false), (9, true)]) 8 true ptree_61 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_65 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false)]) 6
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false)]) pcut_65 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_69 :
    checkCutNonHoles allOrds_515 faces_515 rootBox 0 (mulMask 10 H515 T515) (initML H515) (initML T515) pcut_69 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR515
