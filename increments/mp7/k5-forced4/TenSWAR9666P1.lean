import TenSWAR9666Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9666

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, false), (3, true), (6, true), (7, true), (0, true), (3, true)]) 8
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, false), (3, true), (6, true), (7, true), (0, true), (3, true)])
      (walkML (initML H9666) [(0, false), (0, true), (3, false), (3, true), (6, true), (7, true), (0, true), (3, true)])
      (walkML (initML T9666) [(0, false), (0, true), (3, false), (3, true), (6, true), (7, true), (0, true), (3, true)]) 6 true ptree_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, false), (7, true), (3, true), (6, true)]) 11
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, false), (7, true), (3, true), (6, true)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, false), (7, true), (3, true), (6, true)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, false), (7, true), (3, true), (6, true)]) 7 true ptree_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_17 :
    checkCutNonHoles allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, false)]) 8
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, false)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, false)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, false)]) pcut_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_25 :
    checkCutNonHoles allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false)]) 15
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false)]) pcut_25 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_33 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, false), (3, true), (6, true)]) 11
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, false), (3, true), (6, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, false), (3, true), (6, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, false), (3, true), (6, true)]) 7 true ptree_33 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_41 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, false), (6, false)]) 11
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, false), (6, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, false), (6, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, false), (6, false)]) 7 false ptree_41 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_49 :
    checkCutNonHoles allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, false), (2, true)]) 14
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, false), (2, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, false), (2, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, false), (2, true)]) pcut_49 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_57 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, false), (2, true), (8, false), (5, false), (9, true), (4, true), (1, false), (1, false), (2, true), (9, false), (1, false), (2, true), (4, true), (4, true), (5, false), (5, false), (5, false), (8, true), (8, true)]) 31
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, false), (2, true), (8, false), (5, false), (9, true), (4, true), (1, false), (1, false), (2, true), (9, false), (1, false), (2, true), (4, true), (4, true), (5, false), (5, false), (5, false), (8, true), (8, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, false), (2, true), (8, false), (5, false), (9, true), (4, true), (1, false), (1, false), (2, true), (9, false), (1, false), (2, true), (4, true), (4, true), (5, false), (5, false), (5, false), (8, true), (8, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, false), (2, true), (8, false), (5, false), (9, true), (4, true), (1, false), (1, false), (2, true), (9, false), (1, false), (2, true), (4, true), (4, true), (5, false), (5, false), (5, false), (8, true), (8, true)]) 9 true ptree_57 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_65 :
    checkCutNonHoles allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false)]) 15
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false)]) pcut_65 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_73 :
    checkCutNonHoles allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, false)]) 12
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, false)]) pcut_73 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_81 :
    checkCutNonHoles allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false)]) 14
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false)]) pcut_81 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_89 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true), (1, true)]) 13
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true), (1, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true), (1, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true), (1, true)]) 4 false ptree_89 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_97 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (1, true)]) 13
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (1, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (1, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (1, true)]) 5 true ptree_97 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_105 :
    checkCutNonHoles allOrds_9666 faces_9666 rootBox 0 (mulMask 10 H9666 T9666) (initML H9666) (initML T9666) pcut_105 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9666
