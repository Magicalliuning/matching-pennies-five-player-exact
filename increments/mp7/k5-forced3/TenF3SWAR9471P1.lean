import TenF3SWAR9471Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9471

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (4, false), (7, false), (5, false), (0, true), (1, true), (2, true), (3, true), (6, true), (9, false)]) 33
      (walkP (mulMask 10 H9471 T9471) [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (4, false), (7, false), (5, false), (0, true), (1, true), (2, true), (3, true), (6, true), (9, false)])
      (walkML (initML H9471) [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (4, false), (7, false), (5, false), (0, true), (1, true), (2, true), (3, true), (6, true), (9, false)])
      (walkML (initML T9471) [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (4, false), (7, false), (5, false), (0, true), (1, true), (2, true), (3, true), (6, true), (9, false)]) 8 true ptree_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_4 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true), (5, true)]) 17
      (walkP (mulMask 10 H9471 T9471) [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true), (5, true)])
      (walkML (initML H9471) [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true), (5, true)])
      (walkML (initML T9471) [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true), (5, true)]) pcut_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true), (4, true), (0, true), (1, true), (2, false), (3, true), (5, true), (7, true), (6, true), (8, true), (9, true)]) 37
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true), (4, true), (0, true), (1, true), (2, false), (3, true), (5, true), (7, true), (6, true), (8, true), (9, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true), (4, true), (0, true), (1, true), (2, false), (3, true), (5, true), (7, true), (6, true), (8, true), (9, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true), (4, true), (0, true), (1, true), (2, false), (3, true), (5, true), (7, true), (6, true), (8, true), (9, true)]) 4 false ptree_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, false), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false), (9, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true)]) 44
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, false), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false), (9, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, false), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false), (9, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, false), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false), (9, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true)]) 5 true ptree_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_13 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, true), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false), (9, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true)]) 44
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, true), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false), (9, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, true), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false), (9, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, true), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false), (9, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true)]) 5 true ptree_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_16 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, false)]) 19
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, false)]) pcut_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_19 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, true), (2, true)]) 19
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, true), (2, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, true), (2, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, true), (2, true)]) pcut_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_22 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true), (5, false), (7, false), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true), (4, true), (3, false), (5, true)]) 30
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true), (5, false), (7, false), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true), (4, true), (3, false), (5, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true), (5, false), (7, false), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true), (4, true), (3, false), (5, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true), (5, false), (7, false), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true), (4, true), (3, false), (5, true)]) 7 true ptree_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_25 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true), (5, false), (7, false)]) 18
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true), (5, false), (7, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true), (5, false), (7, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true), (5, false), (7, false)]) pcut_25 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_28 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true)]) 8
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true)]) 5 false ptree_28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_31 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true), (5, false), (8, true), (0, true), (1, false), (6, true), (5, true), (9, true), (7, true), (0, true), (2, false), (6, true), (8, true), (9, true), (3, true), (2, false), (5, false), (1, false), (8, true)]) 26
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true), (5, false), (8, true), (0, true), (1, false), (6, true), (5, true), (9, true), (7, true), (0, true), (2, false), (6, true), (8, true), (9, true), (3, true), (2, false), (5, false), (1, false), (8, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true), (5, false), (8, true), (0, true), (1, false), (6, true), (5, true), (9, true), (7, true), (0, true), (2, false), (6, true), (8, true), (9, true), (3, true), (2, false), (5, false), (1, false), (8, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true), (5, false), (8, true), (0, true), (1, false), (6, true), (5, true), (9, true), (7, true), (0, true), (2, false), (6, true), (8, true), (9, true), (3, true), (2, false), (5, false), (1, false), (8, true)]) 7 false ptree_31 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_34 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, false)]) 4
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, false)]) 9 false ptree_34 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_37 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false), (4, true), (0, false), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true)]) 19
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false), (4, true), (0, false), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false), (4, true), (0, false), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false), (4, true), (0, false), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true)]) pcut_37 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_40 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, false), (7, false), (1, false), (2, true), (8, false), (5, false), (9, false), (0, true), (1, false), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false)]) 37
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, false), (7, false), (1, false), (2, true), (8, false), (5, false), (9, false), (0, true), (1, false), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, false), (7, false), (1, false), (2, true), (8, false), (5, false), (9, false), (0, true), (1, false), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, false), (7, false), (1, false), (2, true), (8, false), (5, false), (9, false), (0, true), (1, false), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false)]) 9 false ptree_40 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_43 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, false), (7, false), (1, false), (2, true), (8, false)]) 26
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, false), (7, false), (1, false), (2, true), (8, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, false), (7, false), (1, false), (2, true), (8, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, false), (7, false), (1, false), (2, true), (8, false)]) 5 true ptree_43 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_46 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, false)]) 22
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, false)]) pcut_46 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_49 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, true)]) 4
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, true)]) pcut_49 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_52 :
    checkCutNonHoles allOrds_9471 faces_9471 rootBox 0 (mulMask 10 H9471 T9471) (initML H9471) (initML T9471) pcut_52 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9471
