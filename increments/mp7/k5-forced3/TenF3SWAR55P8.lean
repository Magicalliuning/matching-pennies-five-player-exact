import TenF3SWAR55Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR55

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, false), (9, true), (2, true), (9, true)]) 12
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, false), (9, true), (2, true), (9, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, false), (9, true), (2, true), (9, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, false), (9, true), (2, true), (9, true)]) 3 true ptree_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_22 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false), (6, true)]) 14
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false), (6, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false), (6, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false), (6, true)]) pcut_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_36 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, false)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, false)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, false)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, false)]) pcut_36 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_50 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true), (2, false), (9, true)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true), (2, false), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true), (2, false), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true), (2, false), (9, true)]) 0 false ptree_50 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_64 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, false), (0, true), (2, true), (1, true), (2, true)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, true), (2, true), (1, true), (2, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, true), (2, true), (1, true), (2, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, true), (2, true), (1, true), (2, true)]) 0 true ptree_64 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_78 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false)]) 9 false ptree_78 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_92 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, false)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, false)]) 9 false ptree_92 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_106 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (6, true), (7, false), (5, true), (4, false), (3, false), (4, false), (7, false), (5, true), (4, false), (7, false), (8, false), (0, false), (3, false), (4, false), (5, true), (6, true), (6, true), (7, false)]) 32
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (6, true), (7, false), (5, true), (4, false), (3, false), (4, false), (7, false), (5, true), (4, false), (7, false), (8, false), (0, false), (3, false), (4, false), (5, true), (6, true), (6, true), (7, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (6, true), (7, false), (5, true), (4, false), (3, false), (4, false), (7, false), (5, true), (4, false), (7, false), (8, false), (0, false), (3, false), (4, false), (5, true), (6, true), (6, true), (7, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (6, true), (7, false), (5, true), (4, false), (3, false), (4, false), (7, false), (5, true), (4, false), (7, false), (8, false), (0, false), (3, false), (4, false), (5, true), (6, true), (6, true), (7, false)]) 8 true ptree_106 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_120 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false), (9, false)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false), (9, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false), (9, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false), (9, false)]) pcut_120 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_134 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, true), (8, true), (7, true), (5, false), (4, true), (5, false), (6, false), (7, false), (6, false), (3, true), (5, false), (6, false), (8, true), (4, false), (0, false), (3, true), (5, false), (6, false), (7, false), (8, true), (4, true), (0, false), (0, false), (1, false), (4, false), (9, false), (2, true), (2, true), (2, true), (3, true), (3, true), (3, true), (5, false), (5, false), (6, false)]) 47
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, true), (8, true), (7, true), (5, false), (4, true), (5, false), (6, false), (7, false), (6, false), (3, true), (5, false), (6, false), (8, true), (4, false), (0, false), (3, true), (5, false), (6, false), (7, false), (8, true), (4, true), (0, false), (0, false), (1, false), (4, false), (9, false), (2, true), (2, true), (2, true), (3, true), (3, true), (3, true), (5, false), (5, false), (6, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, true), (8, true), (7, true), (5, false), (4, true), (5, false), (6, false), (7, false), (6, false), (3, true), (5, false), (6, false), (8, true), (4, false), (0, false), (3, true), (5, false), (6, false), (7, false), (8, true), (4, true), (0, false), (0, false), (1, false), (4, false), (9, false), (2, true), (2, true), (2, true), (3, true), (3, true), (3, true), (5, false), (5, false), (6, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, true), (8, true), (7, true), (5, false), (4, true), (5, false), (6, false), (7, false), (6, false), (3, true), (5, false), (6, false), (8, true), (4, false), (0, false), (3, true), (5, false), (6, false), (7, false), (8, true), (4, true), (0, false), (0, false), (1, false), (4, false), (9, false), (2, true), (2, true), (2, true), (3, true), (3, true), (3, true), (5, false), (5, false), (6, false)]) 6 false ptree_134 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_148 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true), (9, true)]) 12
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true), (9, true)]) 3 true ptree_148 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_162 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, false), (1, false), (2, true)]) 12
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, false), (1, false), (2, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, false), (1, false), (2, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, false), (1, false), (2, true)]) 3 true ptree_162 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_176 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, true), (2, true)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, true), (2, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, true), (2, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, true), (2, true)]) 9 false ptree_176 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_190 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, true), (1, false), (2, false)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, true), (1, false), (2, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, true), (1, false), (2, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, true), (1, false), (2, false)]) 9 true ptree_190 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_204 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, true), (1, false), (2, false)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, true), (1, false), (2, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, true), (1, false), (2, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, true), (1, false), (2, false)]) 9 false ptree_204 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_218 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, true), (9, true), (1, true)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, true), (9, true), (1, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, true), (9, true), (1, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, true), (9, true), (1, true)]) 2 true ptree_218 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_232 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (0, true), (1, true), (2, true), (9, false), (9, false)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, true), (1, true), (2, true), (9, false), (9, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, true), (1, true), (2, true), (9, false), (9, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, true), (1, true), (2, true), (9, false), (9, false)]) 1 false ptree_232 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR55
