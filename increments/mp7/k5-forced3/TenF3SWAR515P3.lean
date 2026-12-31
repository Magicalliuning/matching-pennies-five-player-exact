import TenF3SWAR515Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR515

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_3 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (8, true), (9, true), (5, true), (7, true)]) 16
      (walkP (mulMask 10 H515 T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (8, true), (9, true), (5, true), (7, true)])
      (walkML (initML H515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (8, true), (9, true), (5, true), (7, true)])
      (walkML (initML T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (8, true), (9, true), (5, true), (7, true)]) pcut_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, true)]) 7
      (walkP (mulMask 10 H515 T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, true)])
      (walkML (initML H515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, true)])
      (walkML (initML T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, true)]) 7 true ptree_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_11 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, false)]) 2
      (walkP (mulMask 10 H515 T515) [(0, false), (1, false)])
      (walkML (initML H515) [(0, false), (1, false)])
      (walkML (initML T515) [(0, false), (1, false)]) 0 true ptree_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_15 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false), (9, true)]) 9
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false), (9, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false), (9, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false), (9, true)]) 0 false ptree_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_19 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false), (9, true), (0, false)]) 11
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false), (9, true), (0, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false), (9, true), (0, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false), (9, true), (0, false)]) 9 false ptree_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_23 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, true), (9, true)]) 10
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, true), (9, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, true), (9, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, true), (9, true)]) 0 false ptree_23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_27 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true), (4, true), (5, false), (8, true), (1, false), (3, true), (5, false), (8, false), (4, true), (6, false), (2, false)]) 18
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true), (4, true), (5, false), (8, true), (1, false), (3, true), (5, false), (8, false), (4, true), (6, false), (2, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true), (4, true), (5, false), (8, true), (1, false), (3, true), (5, false), (8, false), (4, true), (6, false), (2, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true), (4, true), (5, false), (8, true), (1, false), (3, true), (5, false), (8, false), (4, true), (6, false), (2, false)]) pcut_27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_31 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (1, false), (8, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true)]) 21
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (1, false), (8, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (1, false), (8, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (1, false), (8, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true)]) 3 true ptree_31 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_35 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, false), (8, true), (2, false), (1, false), (3, true), (4, false), (7, false), (8, false)]) 17
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, false), (8, true), (2, false), (1, false), (3, true), (4, false), (7, false), (8, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, false), (8, true), (2, false), (1, false), (3, true), (4, false), (7, false), (8, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, false), (8, true), (2, false), (1, false), (3, true), (4, false), (7, false), (8, false)]) pcut_35 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_39 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true), (9, false), (8, false), (3, false), (7, true), (1, false), (8, false), (4, false)]) 17
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true), (9, false), (8, false), (3, false), (7, true), (1, false), (8, false), (4, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true), (9, false), (8, false), (3, false), (7, true), (1, false), (8, false), (4, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true), (9, false), (8, false), (3, false), (7, true), (1, false), (8, false), (4, false)]) pcut_39 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_43 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, false)]) 11
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, false)]) 9 false ptree_43 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_47 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false), (7, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (8, false), (1, true), (5, true), (4, true), (0, false), (2, true), (3, false), (6, true), (7, false), (8, false)]) 32
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false), (7, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (8, false), (1, true), (5, true), (4, true), (0, false), (2, true), (3, false), (6, true), (7, false), (8, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false), (7, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (8, false), (1, true), (5, true), (4, true), (0, false), (2, true), (3, false), (6, true), (7, false), (8, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false), (7, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (8, false), (1, true), (5, true), (4, true), (0, false), (2, true), (3, false), (6, true), (7, false), (8, false)]) 9 false ptree_47 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_51 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true)]) 10
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true)]) pcut_51 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_55 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true), (4, true), (1, false), (5, false), (8, false), (3, false), (4, true), (5, false), (6, false), (0, false), (5, false), (7, true), (2, false), (6, false), (9, true), (1, false), (4, true), (7, true), (9, true), (2, true), (0, false), (3, false), (5, false)]) 31
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true), (4, true), (1, false), (5, false), (8, false), (3, false), (4, true), (5, false), (6, false), (0, false), (5, false), (7, true), (2, false), (6, false), (9, true), (1, false), (4, true), (7, true), (9, true), (2, true), (0, false), (3, false), (5, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true), (4, true), (1, false), (5, false), (8, false), (3, false), (4, true), (5, false), (6, false), (0, false), (5, false), (7, true), (2, false), (6, false), (9, true), (1, false), (4, true), (7, true), (9, true), (2, true), (0, false), (3, false), (5, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true), (4, true), (1, false), (5, false), (8, false), (3, false), (4, true), (5, false), (6, false), (0, false), (5, false), (7, true), (2, false), (6, false), (9, true), (1, false), (4, true), (7, true), (9, true), (2, true), (0, false), (3, false), (5, false)]) 6 false ptree_55 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_59 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true)]) 9
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true)]) pcut_59 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_63 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true), (7, false), (5, true), (2, false)]) 11
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true), (7, false), (5, true), (2, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true), (7, false), (5, true), (2, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true), (7, false), (5, true), (2, false)]) pcut_63 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_67 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, false)]) 4
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, false)]) pcut_67 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR515
