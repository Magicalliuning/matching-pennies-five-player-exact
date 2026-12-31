import TenF3SWAR9471Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9471

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_2 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (4, true), (0, true), (7, false), (9, false)]) 28
      (walkP (mulMask 10 H9471 T9471) [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (4, true), (0, true), (7, false), (9, false)])
      (walkML (initML H9471) [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (4, true), (0, true), (7, false), (9, false)])
      (walkML (initML T9471) [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (4, true), (0, true), (7, false), (9, false)]) 5 false ptree_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_5 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true)]) 10
      (walkP (mulMask 10 H9471 T9471) [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true)])
      (walkML (initML H9471) [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true)])
      (walkML (initML T9471) [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true)]) 4 false ptree_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_8 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true), (4, true)]) 28
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true), (4, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true), (4, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true), (4, true)]) pcut_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_11 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, false), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false), (9, false)]) 38
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, false), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false), (9, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, false), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false), (9, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, false), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false), (9, false)]) pcut_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_14 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, true), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false), (9, false)]) 38
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, true), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false), (9, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, true), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false), (9, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, true), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false), (9, false)]) pcut_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_17 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, true), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true)]) 27
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, true), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, true), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, true), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true)]) 4 false ptree_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_20 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false)]) 18
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false)]) pcut_20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_23 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true), (5, false), (7, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, false), (3, false), (5, true), (7, true), (0, true)]) 32
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true), (5, false), (7, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, false), (3, false), (5, true), (7, true), (0, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true), (5, false), (7, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, false), (3, false), (5, true), (7, true), (0, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true), (5, false), (7, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, false), (3, false), (5, true), (7, true), (0, true)]) 1 true ptree_23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_26 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true)]) 16
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true)]) 5 true ptree_26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_29 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true), (5, false), (8, true), (0, true), (1, false), (6, true), (5, true), (9, true), (7, true), (0, true), (2, false), (6, true), (8, true), (9, true), (3, false), (7, false), (1, false), (2, false), (8, true), (5, false)]) 27
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true), (5, false), (8, true), (0, true), (1, false), (6, true), (5, true), (9, true), (7, true), (0, true), (2, false), (6, true), (8, true), (9, true), (3, false), (7, false), (1, false), (2, false), (8, true), (5, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true), (5, false), (8, true), (0, true), (1, false), (6, true), (5, true), (9, true), (7, true), (0, true), (2, false), (6, true), (8, true), (9, true), (3, false), (7, false), (1, false), (2, false), (8, true), (5, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true), (5, false), (8, true), (0, true), (1, false), (6, true), (5, true), (9, true), (7, true), (0, true), (2, false), (6, true), (8, true), (9, true), (3, false), (7, false), (1, false), (2, false), (8, true), (5, false)]) 4 true ptree_29 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_32 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true), (5, false), (8, true), (0, true), (1, false), (6, true), (5, true), (9, true), (7, true), (0, true), (2, false), (6, true), (8, true), (9, true)]) 21
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true), (5, false), (8, true), (0, true), (1, false), (6, true), (5, true), (9, true), (7, true), (0, true), (2, false), (6, true), (8, true), (9, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true), (5, false), (8, true), (0, true), (1, false), (6, true), (5, true), (9, true), (7, true), (0, true), (2, false), (6, true), (8, true), (9, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true), (5, false), (8, true), (0, true), (1, false), (6, true), (5, true), (9, true), (7, true), (0, true), (2, false), (6, true), (8, true), (9, true)]) pcut_32 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_35 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false), (4, true), (0, false), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (4, false), (7, false), (5, false), (0, false), (1, true), (2, true), (3, true), (6, true), (9, false)]) 33
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false), (4, true), (0, false), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (4, false), (7, false), (5, false), (0, false), (1, true), (2, true), (3, true), (6, true), (9, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false), (4, true), (0, false), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (4, false), (7, false), (5, false), (0, false), (1, true), (2, true), (3, true), (6, true), (9, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false), (4, true), (0, false), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (4, false), (7, false), (5, false), (0, false), (1, true), (2, true), (3, true), (6, true), (9, false)]) 8 false ptree_35 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_38 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false), (4, true)]) 11
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false), (4, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false), (4, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false), (4, true)]) pcut_38 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_41 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, false), (7, false), (1, false), (2, true), (8, false), (5, false), (9, true), (0, true), (1, false), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false)]) 37
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, false), (7, false), (1, false), (2, true), (8, false), (5, false), (9, true), (0, true), (1, false), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, false), (7, false), (1, false), (2, true), (8, false), (5, false), (9, true), (0, true), (1, false), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, false), (7, false), (1, false), (2, true), (8, false), (5, false), (9, true), (0, true), (1, false), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false)]) 9 false ptree_41 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_44 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true), (8, false), (5, false), (1, false), (2, true), (7, false)]) 27
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true), (8, false), (5, false), (1, false), (2, true), (7, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true), (8, false), (5, false), (1, false), (2, true), (7, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true), (8, false), (5, false), (1, false), (2, true), (7, false)]) 9 true ptree_44 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_47 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true)]) 14
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true)]) pcut_47 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_50 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false)]) 3
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false)]) pcut_50 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9471
