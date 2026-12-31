import TenF3SWAR55Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR55

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_5 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, false), (2, true), (9, true)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, false), (2, true), (9, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, false), (2, true), (9, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, false), (2, true), (9, true)]) 2 false ptree_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_19 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (4, true), (8, true), (5, true), (7, true), (4, true), (6, true), (8, true), (3, false), (5, true), (2, true), (4, true), (6, true), (8, true)]) 30
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (4, true), (8, true), (5, true), (7, true), (4, true), (6, true), (8, true), (3, false), (5, true), (2, true), (4, true), (6, true), (8, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (4, true), (8, true), (5, true), (7, true), (4, true), (6, true), (8, true), (3, false), (5, true), (2, true), (4, true), (6, true), (8, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (4, true), (8, true), (5, true), (7, true), (4, true), (6, true), (8, true), (3, false), (5, true), (2, true), (4, true), (6, true), (8, true)]) 9 true ptree_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_33 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, true), (2, false)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, true), (2, false)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, true), (2, false)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, true), (2, false)]) 9 true ptree_33 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_47 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, true), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, true), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, true), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, true), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true)]) 9 true ptree_47 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_61 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, false), (0, true), (2, false)]) 7
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, true), (2, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, true), (2, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, true), (2, false)]) 1 true ptree_61 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_75 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false), (9, true), (0, false), (9, true)]) 12
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false), (9, true), (0, false), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false), (9, true), (0, false), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false), (9, true), (0, false), (9, true)]) 3 false ptree_75 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_89 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, false), (1, true), (2, true)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, false), (1, true), (2, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, false), (1, true), (2, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, false), (1, true), (2, true)]) 9 false ptree_89 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_103 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, false), (6, false)]) 14
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, false), (6, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, false), (6, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, false), (6, false)]) pcut_103 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_117 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false), (9, true), (2, true), (3, true), (8, true)]) 14
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false), (9, true), (2, true), (3, true), (8, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false), (9, true), (2, true), (3, true), (8, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false), (9, true), (2, true), (3, true), (8, true)]) 7 false ptree_117 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_131 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, false), (6, true), (7, true), (4, true), (5, true), (3, false), (8, false), (7, false), (8, false), (5, true), (3, false), (8, false), (4, false), (0, false), (3, false), (5, true), (6, true), (6, true), (7, false), (8, false)]) 32
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, false), (6, true), (7, true), (4, true), (5, true), (3, false), (8, false), (7, false), (8, false), (5, true), (3, false), (8, false), (4, false), (0, false), (3, false), (5, true), (6, true), (6, true), (7, false), (8, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, false), (6, true), (7, true), (4, true), (5, true), (3, false), (8, false), (7, false), (8, false), (5, true), (3, false), (8, false), (4, false), (0, false), (3, false), (5, true), (6, true), (6, true), (7, false), (8, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, false), (6, true), (7, true), (4, true), (5, true), (3, false), (8, false), (7, false), (8, false), (5, true), (3, false), (8, false), (4, false), (0, false), (3, false), (5, true), (6, true), (6, true), (7, false), (8, false)]) 4 false ptree_131 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_145 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (4, true), (8, true), (5, true), (7, true), (4, true), (6, true), (8, true)]) 24
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (4, true), (8, true), (5, true), (7, true), (4, true), (6, true), (8, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (4, true), (8, true), (5, true), (7, true), (4, true), (6, true), (8, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (4, true), (8, true), (5, true), (7, true), (4, true), (6, true), (8, true)]) 3 true ptree_145 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_159 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false)]) pcut_159 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_173 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, false), (2, false)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, false), (2, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, false), (2, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, false), (2, false)]) 9 true ptree_173 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_187 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, false), (1, true), (9, false)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, false), (1, true), (9, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, false), (1, true), (9, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, false), (1, true), (9, false)]) 2 true ptree_187 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_201 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, false), (9, true), (1, false)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, false), (9, true), (1, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, false), (9, true), (1, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, false), (9, true), (1, false)]) 2 false ptree_201 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_215 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, true), (9, false), (1, true)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, true), (9, false), (1, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, true), (9, false), (1, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, true), (9, false), (1, true)]) 9 false ptree_215 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_229 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (0, true), (1, false), (2, true), (9, false)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, true), (1, false), (2, true), (9, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, true), (1, false), (2, true), (9, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, true), (1, false), (2, true), (9, false)]) 1 false ptree_229 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_243 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, true), (1, true), (2, true), (4, true), (8, true), (5, true), (9, false), (6, false), (7, false), (3, true), (4, false)]) 11
      (walkP (mulMask 10 H55 T55) [(0, true), (1, true), (2, true), (4, true), (8, true), (5, true), (9, false), (6, false), (7, false), (3, true), (4, false)])
      (walkML (initML H55) [(0, true), (1, true), (2, true), (4, true), (8, true), (5, true), (9, false), (6, false), (7, false), (3, true), (4, false)])
      (walkML (initML T55) [(0, true), (1, true), (2, true), (4, true), (8, true), (5, true), (9, false), (6, false), (7, false), (3, true), (4, false)]) pcut_243 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR55
