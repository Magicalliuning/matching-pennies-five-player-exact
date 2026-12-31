import TenF3SWAR55Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR55

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, false), (9, true), (1, true), (2, true), (9, true)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, false), (9, true), (1, true), (2, true), (9, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, false), (9, true), (1, true), (2, true), (9, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, false), (9, true), (1, true), (2, true), (9, true)]) 0 false ptree_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_15 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, false)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, false)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, false)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, false)]) 9 false ptree_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_29 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, false), (2, true)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, false), (2, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, false), (2, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, false), (2, true)]) pcut_29 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_43 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, true), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, true), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, true), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, true), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true)]) 2 true ptree_43 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_57 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true), (2, true), (9, true), (0, false)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true), (2, true), (9, true), (0, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true), (2, true), (9, true), (0, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true), (2, true), (9, true), (0, false)]) pcut_57 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_71 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false), (9, true), (0, true)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false), (9, true), (0, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false), (9, true), (0, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false), (9, true), (0, true)]) 9 true ptree_71 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_85 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, false)]) 5
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, false), (1, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, false), (1, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, false), (1, false)]) pcut_85 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_99 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, true)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, true)]) pcut_99 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_113 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false), (9, true), (2, false)]) 12
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false), (9, true), (2, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false), (9, true), (2, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false), (9, true), (2, false)]) 3 false ptree_113 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_127 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, false), (2, true)]) 12
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, false), (2, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, false), (2, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, false), (2, true)]) pcut_127 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_141 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, false), (9, true)]) 12
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, false), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, false), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, false), (9, true)]) 3 true ptree_141 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_155 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, true), (9, true)]) 12
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, true), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, true), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, true), (9, true)]) 3 false ptree_155 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_169 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, true), (1, true), (2, true)]) 12
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, true), (1, true), (2, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, true), (1, true), (2, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, true), (1, true), (2, true)]) 3 false ptree_169 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_183 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, false), (9, true), (1, true), (2, true)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, false), (9, true), (1, true), (2, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, false), (9, true), (1, true), (2, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, false), (9, true), (1, true), (2, true)]) 9 false ptree_183 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_197 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, false)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, false)]) pcut_197 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_211 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, false), (9, true), (1, false)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, false), (9, true), (1, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, false), (9, true), (1, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, false), (9, true), (1, false)]) 2 true ptree_211 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_225 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, true), (2, true), (9, true)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, true), (2, true), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, true), (2, true), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, true), (2, true), (9, true)]) pcut_225 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_239 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, true), (1, true), (2, true), (4, true), (8, true), (5, true), (9, false), (6, false), (7, false), (3, true), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, false), (0, false)]) 27
      (walkP (mulMask 10 H55 T55) [(0, true), (1, true), (2, true), (4, true), (8, true), (5, true), (9, false), (6, false), (7, false), (3, true), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, false), (0, false)])
      (walkML (initML H55) [(0, true), (1, true), (2, true), (4, true), (8, true), (5, true), (9, false), (6, false), (7, false), (3, true), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, false), (0, false)])
      (walkML (initML T55) [(0, true), (1, true), (2, true), (4, true), (8, true), (5, true), (9, false), (6, false), (7, false), (3, true), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, false), (0, false)]) 1 true ptree_239 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR55
