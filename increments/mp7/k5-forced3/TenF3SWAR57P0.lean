import TenF3SWAR57Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR57

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (5, false), (0, false), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (7, false), (0, false), (0, false), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (4, true), (6, true), (6, true), (8, true), (0, false), (2, true), (4, true), (6, true), (8, true), (2, true), (8, true)]) 50
      (walkP (mulMask 10 H57 T57) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (5, false), (0, false), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (7, false), (0, false), (0, false), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (4, true), (6, true), (6, true), (8, true), (0, false), (2, true), (4, true), (6, true), (8, true), (2, true), (8, true)])
      (walkML (initML H57) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (5, false), (0, false), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (7, false), (0, false), (0, false), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (4, true), (6, true), (6, true), (8, true), (0, false), (2, true), (4, true), (6, true), (8, true), (2, true), (8, true)])
      (walkML (initML T57) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (5, false), (0, false), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (7, false), (0, false), (0, false), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (4, true), (6, true), (6, true), (8, true), (0, false), (2, true), (4, true), (6, true), (8, true), (2, true), (8, true)]) 9 true ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_8 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, false), (7, false), (3, true)]) 4
      (walkP (mulMask 10 H57 T57) [(0, false), (1, false), (7, false), (3, true)])
      (walkML (initML H57) [(0, false), (1, false), (7, false), (3, true)])
      (walkML (initML T57) [(0, false), (1, false), (7, false), (3, true)]) pcut_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_16 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false), (3, true), (5, true), (8, true), (4, true), (6, true), (5, true), (7, true), (8, true), (3, false), (4, true), (1, true), (5, true), (7, true), (8, true), (9, true)]) 31
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false), (3, true), (5, true), (8, true), (4, true), (6, true), (5, true), (7, true), (8, true), (3, false), (4, true), (1, true), (5, true), (7, true), (8, true), (9, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false), (3, true), (5, true), (8, true), (4, true), (6, true), (5, true), (7, true), (8, true), (3, false), (4, true), (1, true), (5, true), (7, true), (8, true), (9, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false), (3, true), (5, true), (8, true), (4, true), (6, true), (5, true), (7, true), (8, true), (3, false), (4, true), (1, true), (5, true), (7, true), (8, true), (9, true)]) 6 false ptree_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_24 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false)]) 7
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false)]) 1 false ptree_24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_32 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, true), (2, true), (9, true), (0, false), (1, true)]) 8
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, true), (2, true), (9, true), (0, false), (1, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, true), (2, true), (9, true), (0, false), (1, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, true), (2, true), (9, true), (0, false), (1, true)]) 2 false ptree_32 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_40 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true), (6, false), (4, true), (3, true), (4, false)]) 11
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true), (6, false), (4, true), (3, true), (4, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true), (6, false), (4, true), (3, true), (4, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true), (6, false), (4, true), (3, true), (4, false)]) pcut_40 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_48 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, true), (6, false), (3, true), (1, true), (2, false), (5, true), (8, true), (9, true), (4, true), (6, true), (1, true), (5, true), (7, true), (8, true), (9, true), (3, false)]) 23
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, true), (6, false), (3, true), (1, true), (2, false), (5, true), (8, true), (9, true), (4, true), (6, true), (1, true), (5, true), (7, true), (8, true), (9, true), (3, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, true), (6, false), (3, true), (1, true), (2, false), (5, true), (8, true), (9, true), (4, true), (6, true), (1, true), (5, true), (7, true), (8, true), (9, true), (3, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, true), (6, false), (3, true), (1, true), (2, false), (5, true), (8, true), (9, true), (4, true), (6, true), (1, true), (5, true), (7, true), (8, true), (9, true), (3, false)]) 4 false ptree_48 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_56 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false), (5, true), (8, true), (2, false), (4, false), (6, true), (5, false), (7, false), (9, false), (0, false), (1, true), (3, true), (4, false), (7, false), (8, true)]) 23
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false), (5, true), (8, true), (2, false), (4, false), (6, true), (5, false), (7, false), (9, false), (0, false), (1, true), (3, true), (4, false), (7, false), (8, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false), (5, true), (8, true), (2, false), (4, false), (6, true), (5, false), (7, false), (9, false), (0, false), (1, true), (3, true), (4, false), (7, false), (8, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false), (5, true), (8, true), (2, false), (4, false), (6, true), (5, false), (7, false), (9, false), (0, false), (1, true), (3, true), (4, false), (7, false), (8, true)]) 2 false ptree_56 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_64 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false), (2, true), (6, true)]) 18
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false), (2, true), (6, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false), (2, true), (6, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false), (2, true), (6, true)]) pcut_64 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_72 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false), (5, false)]) 16
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false), (5, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false), (5, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false), (5, false)]) pcut_72 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_80 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, false), (3, true), (6, true), (9, true), (5, true), (7, true)]) 17
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, false), (3, true), (6, true), (9, true), (5, true), (7, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, false), (3, true), (6, true), (9, true), (5, true), (7, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, false), (3, true), (6, true), (9, true), (5, true), (7, true)]) pcut_80 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_88 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, true), (5, false), (4, false), (9, false)]) 14
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, true), (5, false), (4, false), (9, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, true), (5, false), (4, false), (9, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, true), (5, false), (4, false), (9, false)]) pcut_88 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_96 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false), (4, false)]) 17
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false), (4, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false), (4, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false), (4, false)]) pcut_96 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_104 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false)]) 10
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false)]) pcut_104 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_112 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true)]) 8
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true)]) 4 true ptree_112 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_120 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, false)]) 4
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, false)]) pcut_120 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_128 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false)]) 11
      (walkP (mulMask 10 H57 T57) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false)])
      (walkML (initML H57) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false)])
      (walkML (initML T57) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false)]) pcut_128 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR57
