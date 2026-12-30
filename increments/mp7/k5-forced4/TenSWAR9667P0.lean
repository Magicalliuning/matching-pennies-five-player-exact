import TenSWAR9667Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9667

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, false), (2, false), (0, true), (1, true), (5, true), (3, true), (6, true)]) 7
      (walkP (mulMask 10 H9667 T9667) [(0, false), (2, false), (0, true), (1, true), (5, true), (3, true), (6, true)])
      (walkML (initML H9667) [(0, false), (2, false), (0, true), (1, true), (5, true), (3, true), (6, true)])
      (walkML (initML T9667) [(0, false), (2, false), (0, true), (1, true), (5, true), (3, true), (6, true)]) 8 true ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, false), (2, false), (1, true), (9, true)]) 5
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, false), (2, false), (1, true), (9, true)])
      (walkML (initML H9667) [(0, true), (3, false), (2, false), (1, true), (9, true)])
      (walkML (initML T9667) [(0, true), (3, false), (2, false), (1, true), (9, true)]) 8 false ptree_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_20 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true), (9, false), (4, false), (1, true), (5, true), (8, true), (4, true), (9, true), (2, true), (5, true), (8, true)]) 24
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true), (9, false), (4, false), (1, true), (5, true), (8, true), (4, true), (9, true), (2, true), (5, true), (8, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true), (9, false), (4, false), (1, true), (5, true), (8, true), (4, true), (9, true), (2, true), (5, true), (8, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true), (9, false), (4, false), (1, true), (5, true), (8, true), (4, true), (9, true), (2, true), (5, true), (8, true)]) 1 false ptree_20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_30 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, false), (6, true), (1, true), (0, true), (5, true), (5, true), (1, true), (7, true)]) 14
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, false), (6, true), (1, true), (0, true), (5, true), (5, true), (1, true), (7, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, false), (6, true), (1, true), (0, true), (5, true), (5, true), (1, true), (7, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, false), (6, true), (1, true), (0, true), (5, true), (5, true), (1, true), (7, true)]) 2 true ptree_30 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_40 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, true), (4, false), (6, false), (3, false), (5, false), (0, true), (1, false), (1, false), (2, true), (5, false), (5, false), (7, true), (8, true), (9, true)]) 22
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, true), (4, false), (6, false), (3, false), (5, false), (0, true), (1, false), (1, false), (2, true), (5, false), (5, false), (7, true), (8, true), (9, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, true), (4, false), (6, false), (3, false), (5, false), (0, true), (1, false), (1, false), (2, true), (5, false), (5, false), (7, true), (8, true), (9, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, true), (4, false), (6, false), (3, false), (5, false), (0, true), (1, false), (1, false), (2, true), (5, false), (5, false), (7, true), (8, true), (9, true)]) 3 false ptree_40 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_50 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true), (3, false), (4, false), (9, false)]) 17
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true), (3, false), (4, false), (9, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true), (3, false), (4, false), (9, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true), (3, false), (4, false), (9, false)]) pcut_50 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_60 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, false), (1, true), (5, true), (6, true), (7, true), (3, true), (2, false), (4, false), (8, false), (9, true), (0, true), (3, false), (9, false), (1, true), (1, true), (1, true)]) 38
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, false), (1, true), (5, true), (6, true), (7, true), (3, true), (2, false), (4, false), (8, false), (9, true), (0, true), (3, false), (9, false), (1, true), (1, true), (1, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, false), (1, true), (5, true), (6, true), (7, true), (3, true), (2, false), (4, false), (8, false), (9, true), (0, true), (3, false), (9, false), (1, true), (1, true), (1, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, false), (1, true), (5, true), (6, true), (7, true), (3, true), (2, false), (4, false), (8, false), (9, true), (0, true), (3, false), (9, false), (1, true), (1, true), (1, true)]) 2 false ptree_60 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_70 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, false), (9, true)]) 19
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, false), (9, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, false), (9, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, false), (9, true)]) pcut_70 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_80 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false)]) 14
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false)]) pcut_80 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_90 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false), (6, false)]) 16
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false), (6, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false), (6, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false), (6, false)]) pcut_90 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_100 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true)]) 8
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true)]) pcut_100 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_110 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, true), (8, false), (9, false), (5, true), (1, true), (4, false), (5, true), (5, true), (8, false), (8, false), (9, false), (9, false), (0, true), (2, false), (1, true), (3, true), (4, false), (5, true), (6, true), (8, false), (9, false), (7, true), (2, true)]) 34
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, true), (8, false), (9, false), (5, true), (1, true), (4, false), (5, true), (5, true), (8, false), (8, false), (9, false), (9, false), (0, true), (2, false), (1, true), (3, true), (4, false), (5, true), (6, true), (8, false), (9, false), (7, true), (2, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, true), (8, false), (9, false), (5, true), (1, true), (4, false), (5, true), (5, true), (8, false), (8, false), (9, false), (9, false), (0, true), (2, false), (1, true), (3, true), (4, false), (5, true), (6, true), (8, false), (9, false), (7, true), (2, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, true), (8, false), (9, false), (5, true), (1, true), (4, false), (5, true), (5, true), (8, false), (8, false), (9, false), (9, false), (0, true), (2, false), (1, true), (3, true), (4, false), (5, true), (6, true), (8, false), (9, false), (7, true), (2, true)]) 0 false ptree_110 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_120 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, true)]) 11
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, true)]) pcut_120 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_130 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true)]) 6
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true)]) pcut_130 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9667
