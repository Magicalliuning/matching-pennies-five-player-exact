import TenF3SWAR57Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR57

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_6 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, false), (7, false), (3, false), (5, true)]) 5
      (walkP (mulMask 10 H57 T57) [(0, false), (1, false), (7, false), (3, false), (5, true)])
      (walkML (initML H57) [(0, false), (1, false), (7, false), (3, false), (5, true)])
      (walkML (initML T57) [(0, false), (1, false), (7, false), (3, false), (5, true)]) pcut_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_14 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false), (3, true), (5, true), (8, true), (4, true), (6, true), (5, true), (7, true), (8, true), (3, false), (4, false), (1, true), (5, true), (7, true), (8, true), (9, true), (6, false), (0, false), (0, false), (1, true), (1, true), (2, true), (3, true), (4, true), (6, true), (0, false), (5, true), (5, true), (5, true), (7, true), (7, true), (7, true), (8, true), (1, true), (8, true), (8, true), (9, true)]) 52
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false), (3, true), (5, true), (8, true), (4, true), (6, true), (5, true), (7, true), (8, true), (3, false), (4, false), (1, true), (5, true), (7, true), (8, true), (9, true), (6, false), (0, false), (0, false), (1, true), (1, true), (2, true), (3, true), (4, true), (6, true), (0, false), (5, true), (5, true), (5, true), (7, true), (7, true), (7, true), (8, true), (1, true), (8, true), (8, true), (9, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false), (3, true), (5, true), (8, true), (4, true), (6, true), (5, true), (7, true), (8, true), (3, false), (4, false), (1, true), (5, true), (7, true), (8, true), (9, true), (6, false), (0, false), (0, false), (1, true), (1, true), (2, true), (3, true), (4, true), (6, true), (0, false), (5, true), (5, true), (5, true), (7, true), (7, true), (7, true), (8, true), (1, true), (8, true), (8, true), (9, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false), (3, true), (5, true), (8, true), (4, true), (6, true), (5, true), (7, true), (8, true), (3, false), (4, false), (1, true), (5, true), (7, true), (8, true), (9, true), (6, false), (0, false), (0, false), (1, true), (1, true), (2, true), (3, true), (4, true), (6, true), (0, false), (5, true), (5, true), (5, true), (7, true), (7, true), (7, true), (8, true), (1, true), (8, true), (8, true), (9, true)]) 9 true ptree_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_22 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true)]) 9
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true)]) 9 false ptree_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_30 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true)]) 6
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true)]) pcut_30 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_38 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true), (6, false), (4, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false)]) 23
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true), (6, false), (4, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true), (6, false), (4, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true), (6, false), (4, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false)]) 4 false ptree_38 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_46 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, false), (8, true), (6, true), (5, true), (2, false), (3, true), (1, false), (4, false), (7, false), (8, false)]) 17
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, false), (8, true), (6, true), (5, true), (2, false), (3, true), (1, false), (4, false), (7, false), (8, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, false), (8, true), (6, true), (5, true), (2, false), (3, true), (1, false), (4, false), (7, false), (8, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, false), (8, true), (6, true), (5, true), (2, false), (3, true), (1, false), (4, false), (7, false), (8, false)]) pcut_46 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_54 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false), (5, true), (8, true), (2, false), (4, false), (6, true), (5, false), (7, false), (9, false), (0, false), (1, true), (3, true), (4, false), (7, false), (8, true), (2, true), (3, true), (5, true), (0, false), (1, true), (4, false), (6, true), (7, false), (8, true)]) 32
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false), (5, true), (8, true), (2, false), (4, false), (6, true), (5, false), (7, false), (9, false), (0, false), (1, true), (3, true), (4, false), (7, false), (8, true), (2, true), (3, true), (5, true), (0, false), (1, true), (4, false), (6, true), (7, false), (8, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false), (5, true), (8, true), (2, false), (4, false), (6, true), (5, false), (7, false), (9, false), (0, false), (1, true), (3, true), (4, false), (7, false), (8, true), (2, true), (3, true), (5, true), (0, false), (1, true), (4, false), (6, true), (7, false), (8, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false), (5, true), (8, true), (2, false), (4, false), (6, true), (5, false), (7, false), (9, false), (0, false), (1, true), (3, true), (4, false), (7, false), (8, true), (2, true), (3, true), (5, true), (0, false), (1, true), (4, false), (6, true), (7, false), (8, true)]) 9 true ptree_54 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_62 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false), (2, true), (6, true), (1, false), (8, false), (4, false), (5, true), (7, false), (9, true), (6, true), (1, true), (0, false), (3, false), (4, false), (5, true), (7, false), (9, true), (8, true), (0, false), (0, false), (1, false), (2, false), (8, false), (3, false), (4, false), (4, false), (5, true), (5, true), (5, true), (6, true), (6, true)]) 46
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false), (2, true), (6, true), (1, false), (8, false), (4, false), (5, true), (7, false), (9, true), (6, true), (1, true), (0, false), (3, false), (4, false), (5, true), (7, false), (9, true), (8, true), (0, false), (0, false), (1, false), (2, false), (8, false), (3, false), (4, false), (4, false), (5, true), (5, true), (5, true), (6, true), (6, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false), (2, true), (6, true), (1, false), (8, false), (4, false), (5, true), (7, false), (9, true), (6, true), (1, true), (0, false), (3, false), (4, false), (5, true), (7, false), (9, true), (8, true), (0, false), (0, false), (1, false), (2, false), (8, false), (3, false), (4, false), (4, false), (5, true), (5, true), (5, true), (6, true), (6, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false), (2, true), (6, true), (1, false), (8, false), (4, false), (5, true), (7, false), (9, true), (6, true), (1, true), (0, false), (3, false), (4, false), (5, true), (7, false), (9, true), (8, true), (0, false), (0, false), (1, false), (2, false), (8, false), (3, false), (4, false), (4, false), (5, true), (5, true), (5, true), (6, true), (6, true)]) 6 true ptree_62 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_70 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false), (5, false), (6, false), (9, false), (0, false), (1, true), (4, false), (7, false), (8, true), (2, true), (3, true), (5, true), (0, false), (1, true), (4, false), (6, false), (7, false), (8, true)]) 32
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false), (5, false), (6, false), (9, false), (0, false), (1, true), (4, false), (7, false), (8, true), (2, true), (3, true), (5, true), (0, false), (1, true), (4, false), (6, false), (7, false), (8, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false), (5, false), (6, false), (9, false), (0, false), (1, true), (4, false), (7, false), (8, true), (2, true), (3, true), (5, true), (0, false), (1, true), (4, false), (6, false), (7, false), (8, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false), (5, false), (6, false), (9, false), (0, false), (1, true), (4, false), (7, false), (8, true), (2, true), (3, true), (5, true), (0, false), (1, true), (4, false), (6, false), (7, false), (8, true)]) 9 false ptree_70 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_78 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, false), (3, true), (6, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false)]) 23
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, false), (3, true), (6, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, false), (3, true), (6, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, false), (3, true), (6, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false)]) 5 false ptree_78 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_86 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, true), (5, false), (4, false), (9, false), (3, true), (6, false), (5, false), (5, false), (6, false), (6, false), (7, true), (8, true), (8, true), (1, true), (3, true), (4, true), (0, false), (2, true), (5, false), (6, false), (7, true)]) 31
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, true), (5, false), (4, false), (9, false), (3, true), (6, false), (5, false), (5, false), (6, false), (6, false), (7, true), (8, true), (8, true), (1, true), (3, true), (4, true), (0, false), (2, true), (5, false), (6, false), (7, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, true), (5, false), (4, false), (9, false), (3, true), (6, false), (5, false), (5, false), (6, false), (6, false), (7, true), (8, true), (8, true), (1, true), (3, true), (4, true), (0, false), (2, true), (5, false), (6, false), (7, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, true), (5, false), (4, false), (9, false), (3, true), (6, false), (5, false), (5, false), (6, false), (6, false), (7, true), (8, true), (8, true), (1, true), (3, true), (4, true), (0, false), (2, true), (5, false), (6, false), (7, true)]) 8 true ptree_86 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_94 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false), (4, false), (8, false), (9, false), (3, false), (5, true), (6, true), (8, false), (1, true), (5, true), (4, true), (0, false), (2, true), (3, false), (6, true), (7, false), (8, false)]) 32
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false), (4, false), (8, false), (9, false), (3, false), (5, true), (6, true), (8, false), (1, true), (5, true), (4, true), (0, false), (2, true), (3, false), (6, true), (7, false), (8, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false), (4, false), (8, false), (9, false), (3, false), (5, true), (6, true), (8, false), (1, true), (5, true), (4, true), (0, false), (2, true), (3, false), (6, true), (7, false), (8, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false), (4, false), (8, false), (9, false), (3, false), (5, true), (6, true), (8, false), (1, true), (5, true), (4, true), (0, false), (2, true), (3, false), (6, true), (7, false), (8, false)]) 9 false ptree_94 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_102 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, true), (5, false), (5, false), (6, false), (8, true), (4, false)]) 17
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, true), (5, false), (5, false), (6, false), (8, true), (4, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, true), (5, false), (5, false), (6, false), (8, true), (4, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, true), (5, false), (5, false), (6, false), (8, true), (4, false)]) pcut_102 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_110 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false), (1, true), (7, true)]) 11
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false), (1, true), (7, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false), (1, true), (7, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false), (1, true), (7, true)]) pcut_110 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_118 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (4, true)]) 6
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, true), (4, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, true), (4, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, true), (4, true)]) 0 true ptree_118 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_126 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false)]) 32
      (walkP (mulMask 10 H57 T57) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false)])
      (walkML (initML H57) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false)])
      (walkML (initML T57) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false)]) 8 false ptree_126 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR57
