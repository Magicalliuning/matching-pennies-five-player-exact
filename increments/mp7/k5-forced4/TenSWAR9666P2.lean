import TenSWAR9666Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9666

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_2 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (3, true)]) 10
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (3, true)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (3, true)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (3, true)]) 6 false ptree_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, false), (7, true)]) 9
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, false), (7, true)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, false), (7, true)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, false), (7, true)]) 3 false ptree_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_18 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, false), (6, false), (7, true)]) 12
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, false), (6, false), (7, true)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, false), (6, false), (7, true)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, false), (6, false), (7, true)]) 1 true ptree_18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_26 :
    checkCutNonHoles allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true)]) 13
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true)]) pcut_26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_34 :
    checkCutNonHoles allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, false), (3, false)]) 10
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, false), (3, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, false), (3, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, false), (3, false)]) pcut_34 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_42 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (1, false)]) 13
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (1, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (1, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (1, false)]) 2 true ptree_42 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_50 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false), (8, true), (5, true), (9, true), (2, false), (8, false), (2, false), (4, false), (1, true), (2, false), (4, false), (9, false), (1, true), (2, false), (4, false), (5, true), (5, true), (8, false), (9, true), (0, true), (3, false), (9, false)]) 35
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false), (8, true), (5, true), (9, true), (2, false), (8, false), (2, false), (4, false), (1, true), (2, false), (4, false), (9, false), (1, true), (2, false), (4, false), (5, true), (5, true), (8, false), (9, true), (0, true), (3, false), (9, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false), (8, true), (5, true), (9, true), (2, false), (8, false), (2, false), (4, false), (1, true), (2, false), (4, false), (9, false), (1, true), (2, false), (4, false), (5, true), (5, true), (8, false), (9, true), (0, true), (3, false), (9, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false), (8, true), (5, true), (9, true), (2, false), (8, false), (2, false), (4, false), (1, true), (2, false), (4, false), (9, false), (1, true), (2, false), (4, false), (5, true), (5, true), (8, false), (9, true), (0, true), (3, false), (9, false)]) 1 true ptree_50 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_58 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, false), (2, true), (8, true), (4, true), (9, true), (5, false), (8, false), (1, false), (5, false), (2, true), (1, false), (5, false), (9, false), (1, false), (2, true), (4, true), (4, true), (5, false), (8, false), (9, true), (0, false), (3, false), (9, false), (1, false), (1, false), (2, true)]) 38
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, false), (2, true), (8, true), (4, true), (9, true), (5, false), (8, false), (1, false), (5, false), (2, true), (1, false), (5, false), (9, false), (1, false), (2, true), (4, true), (4, true), (5, false), (8, false), (9, true), (0, false), (3, false), (9, false), (1, false), (1, false), (2, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, false), (2, true), (8, true), (4, true), (9, true), (5, false), (8, false), (1, false), (5, false), (2, true), (1, false), (5, false), (9, false), (1, false), (2, true), (4, true), (4, true), (5, false), (8, false), (9, true), (0, false), (3, false), (9, false), (1, false), (1, false), (2, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, false), (2, true), (8, true), (4, true), (9, true), (5, false), (8, false), (1, false), (5, false), (2, true), (1, false), (5, false), (9, false), (1, false), (2, true), (4, true), (4, true), (5, false), (8, false), (9, true), (0, false), (3, false), (9, false), (1, false), (1, false), (2, true)]) 2 true ptree_58 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_66 :
    checkCutNonHoles allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true), (4, false)]) 14
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true), (4, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true), (4, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true), (4, false)]) pcut_66 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_74 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (1, false)]) 13
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (1, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (1, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (1, false)]) 5 false ptree_74 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_82 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true)]) 12
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true)]) 1 false ptree_82 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_90 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true)]) 12
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true)]) 1 false ptree_90 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_98 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true)]) 12
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true)]) 1 false ptree_98 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9666
