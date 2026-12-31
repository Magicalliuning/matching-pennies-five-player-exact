import TenF3SWAR55Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR55

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_3 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, false), (2, true), (9, false)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, false), (2, true), (9, false)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, false), (2, true), (9, false)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, false), (2, true), (9, false)]) 9 true ptree_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_17 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (4, true), (8, true), (5, true), (7, true), (4, true), (6, true), (8, true), (3, false), (5, false), (2, true), (4, true), (6, true), (8, true), (9, true), (7, false), (0, false), (0, false), (1, true), (2, true), (2, true), (3, true), (5, true), (7, true), (0, false), (4, true), (4, true), (4, true), (6, true), (6, true), (6, true), (8, true), (2, true), (8, true), (8, true), (9, true)]) 52
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (4, true), (8, true), (5, true), (7, true), (4, true), (6, true), (8, true), (3, false), (5, false), (2, true), (4, true), (6, true), (8, true), (9, true), (7, false), (0, false), (0, false), (1, true), (2, true), (2, true), (3, true), (5, true), (7, true), (0, false), (4, true), (4, true), (4, true), (6, true), (6, true), (6, true), (8, true), (2, true), (8, true), (8, true), (9, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (4, true), (8, true), (5, true), (7, true), (4, true), (6, true), (8, true), (3, false), (5, false), (2, true), (4, true), (6, true), (8, true), (9, true), (7, false), (0, false), (0, false), (1, true), (2, true), (2, true), (3, true), (5, true), (7, true), (0, false), (4, true), (4, true), (4, true), (6, true), (6, true), (6, true), (8, true), (2, true), (8, true), (8, true), (9, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (4, true), (8, true), (5, true), (7, true), (4, true), (6, true), (8, true), (3, false), (5, false), (2, true), (4, true), (6, true), (8, true), (9, true), (7, false), (0, false), (0, false), (1, true), (2, true), (2, true), (3, true), (5, true), (7, true), (0, false), (4, true), (4, true), (4, true), (6, true), (6, true), (6, true), (8, true), (2, true), (8, true), (8, true), (9, true)]) 9 true ptree_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_31 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, false), (9, true)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, false), (9, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, false), (9, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, false), (9, true)]) pcut_31 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_45 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, true), (1, true), (2, true), (9, true), (0, false), (1, true)]) 8
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, true), (1, true), (2, true), (9, true), (0, false), (1, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, true), (1, true), (2, true), (9, true), (0, false), (1, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, true), (1, true), (2, true), (9, true), (0, false), (1, true)]) 2 false ptree_45 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_59 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true), (2, false)]) 8
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true), (2, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true), (2, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true), (2, false)]) pcut_59 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_73 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false), (9, false)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false), (9, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false), (9, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false), (9, false)]) pcut_73 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_87 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, false), (1, false)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, false), (1, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, false), (1, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, false), (1, false)]) 2 false ptree_87 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_101 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, false), (6, false), (4, true), (5, false), (8, true), (7, true), (3, true), (4, true), (8, false), (0, false), (3, true), (4, true), (5, false), (5, false), (5, false), (6, false), (6, false), (6, false), (7, true), (7, true)]) 32
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, false), (6, false), (4, true), (5, false), (8, true), (7, true), (3, true), (4, true), (8, false), (0, false), (3, true), (4, true), (5, false), (5, false), (5, false), (6, false), (6, false), (6, false), (7, true), (7, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, false), (6, false), (4, true), (5, false), (8, true), (7, true), (3, true), (4, true), (8, false), (0, false), (3, true), (4, true), (5, false), (5, false), (5, false), (6, false), (6, false), (6, false), (7, true), (7, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, false), (6, false), (4, true), (5, false), (8, true), (7, true), (3, true), (4, true), (8, false), (0, false), (3, true), (4, true), (5, false), (5, false), (5, false), (6, false), (6, false), (6, false), (7, true), (7, true)]) 8 true ptree_101 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_115 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false), (9, true), (2, true), (3, false), (6, true)]) 14
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false), (9, true), (2, true), (3, false), (6, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false), (9, true), (2, true), (3, false), (6, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false), (9, true), (2, true), (3, false), (6, true)]) 7 false ptree_115 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_129 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, false), (6, true), (7, false), (5, true), (8, false), (4, true), (3, false), (3, false), (5, true), (4, false), (0, false), (3, false), (5, true), (6, true), (6, true), (7, true), (7, true), (8, false)]) 30
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, false), (6, true), (7, false), (5, true), (8, false), (4, true), (3, false), (3, false), (5, true), (4, false), (0, false), (3, false), (5, true), (6, true), (6, true), (7, true), (7, true), (8, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, false), (6, true), (7, false), (5, true), (8, false), (4, true), (3, false), (3, false), (5, true), (4, false), (0, false), (3, false), (5, true), (6, true), (6, true), (7, true), (7, true), (8, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, false), (6, true), (7, false), (5, true), (8, false), (4, true), (3, false), (3, false), (5, true), (4, false), (0, false), (3, false), (5, true), (6, true), (6, true), (7, true), (7, true), (8, false)]) 8 false ptree_129 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_143 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true), (9, false)]) 12
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true), (9, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true), (9, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true), (9, false)]) 3 false ptree_143 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_157 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, false)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, false)]) pcut_157 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_171 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, false)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, false)]) pcut_171 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_185 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, false), (1, false), (9, true)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, false), (1, false), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, false), (1, false), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, false), (1, false), (9, true)]) 2 true ptree_185 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_199 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, false), (9, false), (1, false)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, false), (9, false), (1, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, false), (9, false), (1, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, false), (9, false), (1, false)]) 2 true ptree_199 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_213 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, false), (9, true)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, false), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, false), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, false), (9, true)]) pcut_213 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_227 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (0, true), (1, false), (2, false)]) 8
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, true), (1, false), (2, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, true), (1, false), (2, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, true), (1, false), (2, false)]) 9 true ptree_227 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_241 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, true), (1, true), (2, true), (4, true), (8, true), (5, true), (9, false), (6, false), (7, false), (3, true), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false)]) 32
      (walkP (mulMask 10 H55 T55) [(0, true), (1, true), (2, true), (4, true), (8, true), (5, true), (9, false), (6, false), (7, false), (3, true), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false)])
      (walkML (initML H55) [(0, true), (1, true), (2, true), (4, true), (8, true), (5, true), (9, false), (6, false), (7, false), (3, true), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false)])
      (walkML (initML T55) [(0, true), (1, true), (2, true), (4, true), (8, true), (5, true), (9, false), (6, false), (7, false), (3, true), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, true), (2, true), (5, true), (0, false), (1, true), (3, true), (6, false), (7, false), (9, false)]) 8 false ptree_241 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR55
