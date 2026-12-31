import TenF3SWAR4825Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR4825

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_2 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, false), (1, false), (8, true), (4, false)]) 4
      (walkP (mulMask 10 H4825 T4825) [(0, false), (1, false), (8, true), (4, false)])
      (walkML (initML H4825) [(0, false), (1, false), (8, true), (4, false)])
      (walkML (initML T4825) [(0, false), (1, false), (8, true), (4, false)]) pcut_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, false), (2, true), (9, true)]) 5
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, false), (2, true), (9, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, false), (2, true), (9, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, false), (2, true), (9, true)]) 8 true ptree_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_14 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (6, true), (8, false), (2, true), (5, true), (9, true), (0, true), (3, false), (7, true), (1, true), (8, true), (0, true), (5, true), (7, true), (1, false), (9, true), (2, false), (3, false), (5, true), (7, true)]) 23
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, false), (6, true), (8, false), (2, true), (5, true), (9, true), (0, true), (3, false), (7, true), (1, true), (8, true), (0, true), (5, true), (7, true), (1, false), (9, true), (2, false), (3, false), (5, true), (7, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, false), (6, true), (8, false), (2, true), (5, true), (9, true), (0, true), (3, false), (7, true), (1, true), (8, true), (0, true), (5, true), (7, true), (1, false), (9, true), (2, false), (3, false), (5, true), (7, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, false), (6, true), (8, false), (2, true), (5, true), (9, true), (0, true), (3, false), (7, true), (1, true), (8, true), (0, true), (5, true), (7, true), (1, false), (9, true), (2, false), (3, false), (5, true), (7, true)]) 8 false ptree_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_20 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, false), (3, true), (6, false), (7, false)]) 8
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, false), (3, true), (6, false), (7, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, false), (3, true), (6, false), (7, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, false), (3, true), (6, false), (7, false)]) pcut_20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_26 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, false), (5, true), (6, true), (0, false), (1, false), (7, false), (7, false)]) 14
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, false), (5, true), (6, true), (0, false), (1, false), (7, false), (7, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, false), (5, true), (6, true), (0, false), (1, false), (7, false), (7, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, false), (5, true), (6, true), (0, false), (1, false), (7, false), (7, false)]) pcut_26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_32 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, true)]) 26
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, true)]) 9 false ptree_32 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_38 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false)]) 7
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false)]) pcut_38 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_44 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (9, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, true), (5, false), (6, false), (9, true), (7, true)]) 33
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (9, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, true), (5, false), (6, false), (9, true), (7, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (9, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, true), (5, false), (6, false), (9, true), (7, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (9, true), (0, true), (8, true), (2, true), (1, false), (3, true), (4, true), (5, false), (6, false), (9, true), (7, true)]) 0 false ptree_44 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_50 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false), (9, false), (8, true), (2, false), (5, false), (0, true), (0, true), (3, true), (3, true), (4, false), (7, false), (8, true), (2, true), (1, false), (4, false), (6, false), (7, false)]) 32
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false), (9, false), (8, true), (2, false), (5, false), (0, true), (0, true), (3, true), (3, true), (4, false), (7, false), (8, true), (2, true), (1, false), (4, false), (6, false), (7, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false), (9, false), (8, true), (2, false), (5, false), (0, true), (0, true), (3, true), (3, true), (4, false), (7, false), (8, true), (2, true), (1, false), (4, false), (6, false), (7, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false), (9, false), (8, true), (2, false), (5, false), (0, true), (0, true), (3, true), (3, true), (4, false), (7, false), (8, true), (2, true), (1, false), (4, false), (6, false), (7, false)]) 5 true ptree_50 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_56 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false)]) 11
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false)]) 9 true ptree_56 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_62 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false), (0, false)]) 14
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false), (0, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false), (0, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false), (0, false)]) pcut_62 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_68 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false), (0, true), (8, true), (2, false), (6, false), (7, false), (3, true), (5, false), (6, false), (9, true), (8, true), (2, false), (1, false), (3, true), (4, false), (5, false), (6, false)]) 31
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false), (0, true), (8, true), (2, false), (6, false), (7, false), (3, true), (5, false), (6, false), (9, true), (8, true), (2, false), (1, false), (3, true), (4, false), (5, false), (6, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false), (0, true), (8, true), (2, false), (6, false), (7, false), (3, true), (5, false), (6, false), (9, true), (8, true), (2, false), (1, false), (3, true), (4, false), (5, false), (6, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false), (0, true), (8, true), (2, false), (6, false), (7, false), (3, true), (5, false), (6, false), (9, true), (8, true), (2, false), (1, false), (3, true), (4, false), (5, false), (6, false)]) 9 true ptree_68 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_74 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, false), (2, true), (4, true), (7, true), (3, true), (8, false), (9, true), (6, false), (0, true), (3, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true)]) 36
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, false), (2, true), (4, true), (7, true), (3, true), (8, false), (9, true), (6, false), (0, true), (3, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, false), (2, true), (4, true), (7, true), (3, true), (8, false), (9, true), (6, false), (0, true), (3, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, false), (2, true), (4, true), (7, true), (3, true), (8, false), (9, true), (6, false), (0, true), (3, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true)]) 8 false ptree_74 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_80 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, true), (6, false), (0, false), (3, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (8, false)]) 37
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, true), (6, false), (0, false), (3, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (8, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, true), (6, false), (0, false), (3, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (8, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, true), (6, false), (0, false), (3, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (8, false)]) 6 false ptree_80 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_86 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false)]) 16
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false)]) pcut_86 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_92 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true)]) 4
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true)]) pcut_92 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR4825
