import TenF3SWAR55Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR55

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, false), (9, true), (2, true)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, false), (9, true), (2, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, false), (9, true), (2, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, false), (9, true), (2, true)]) 9 false ptree_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_23 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true)]) 12
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true)]) pcut_23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_37 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true)]) 8
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true)]) pcut_37 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_51 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true), (2, true), (9, false), (0, false)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true), (2, true), (9, false), (0, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true), (2, true), (9, false), (0, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true), (2, true), (9, false), (0, false)]) 1 true ptree_51 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_65 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, false), (0, true), (2, true), (1, false)]) 8
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, true), (2, true), (1, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, true), (2, true), (1, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, true), (2, true), (1, false)]) pcut_65 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_79 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, true), (3, true), (6, false), (4, true), (8, true), (5, true), (7, false), (4, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (9, false), (4, true)]) 26
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, true), (3, true), (6, false), (4, true), (8, true), (5, true), (7, false), (4, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (9, false), (4, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, true), (3, true), (6, false), (4, true), (8, true), (5, true), (7, false), (4, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (9, false), (4, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, true), (3, true), (6, false), (4, true), (8, true), (5, true), (7, false), (4, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (9, false), (4, true)]) 5 true ptree_79 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_93 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, true), (9, false)]) 12
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, true), (9, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, true), (9, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, true), (9, false)]) 3 true ptree_93 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_107 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (6, true), (7, false), (5, true), (4, false), (3, false), (4, false), (7, false), (5, true)]) 22
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (6, true), (7, false), (5, true), (4, false), (3, false), (4, false), (7, false), (5, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (6, true), (7, false), (5, true), (4, false), (3, false), (4, false), (7, false), (5, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (6, true), (7, false), (5, true), (4, false), (3, false), (4, false), (7, false), (5, true)]) pcut_107 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_121 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, false), (2, false)]) 12
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, false), (2, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, false), (2, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, false), (2, false)]) 3 false ptree_121 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_135 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, true), (8, true), (7, true), (5, false), (4, true), (5, false), (6, false), (7, false), (6, false), (3, true), (5, false), (6, false), (8, true), (4, false), (0, false), (3, true), (5, false), (6, false), (7, false), (8, true)]) 32
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, true), (8, true), (7, true), (5, false), (4, true), (5, false), (6, false), (7, false), (6, false), (3, true), (5, false), (6, false), (8, true), (4, false), (0, false), (3, true), (5, false), (6, false), (7, false), (8, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, true), (8, true), (7, true), (5, false), (4, true), (5, false), (6, false), (7, false), (6, false), (3, true), (5, false), (6, false), (8, true), (4, false), (0, false), (3, true), (5, false), (6, false), (7, false), (8, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, true), (8, true), (7, true), (5, false), (4, true), (5, false), (6, false), (7, false), (6, false), (3, true), (5, false), (6, false), (8, true), (4, false), (0, false), (3, true), (5, false), (6, false), (7, false), (8, true)]) 4 false ptree_135 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_149 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true), (9, false)]) 12
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true), (9, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true), (9, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true), (9, false)]) pcut_149 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_163 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, false), (1, false), (2, true)]) 12
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, false), (1, false), (2, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, false), (1, false), (2, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, false), (1, false), (2, true)]) pcut_163 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_177 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true)]) pcut_177 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_191 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, true), (1, false), (2, true), (9, true)]) 12
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, true), (1, false), (2, true), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, true), (1, false), (2, true), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, true), (1, false), (2, true), (9, true)]) 3 false ptree_191 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_205 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, true), (1, false), (2, true)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, true), (1, false), (2, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, true), (1, false), (2, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, true), (1, false), (2, true)]) 9 false ptree_205 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_219 :
    checkCutNonHoles allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, true), (9, true), (1, false)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, true), (9, true), (1, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, true), (9, true), (1, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, true), (9, true), (1, false)]) pcut_219 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_233 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (0, true), (1, true), (2, true), (9, false)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, true), (1, true), (2, true), (9, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, true), (1, true), (2, true), (9, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, true), (1, true), (2, true), (9, false)]) 9 true ptree_233 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR55
