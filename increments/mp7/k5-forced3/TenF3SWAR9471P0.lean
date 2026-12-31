import TenF3SWAR9471Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9471

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (4, false), (7, false), (5, false), (0, true), (1, true), (2, true), (3, true), (6, true), (9, false), (8, false), (0, true), (1, true), (1, true), (2, true), (2, true), (3, true), (3, true), (4, true)]) 42
      (walkP (mulMask 10 H9471 T9471) [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (4, false), (7, false), (5, false), (0, true), (1, true), (2, true), (3, true), (6, true), (9, false), (8, false), (0, true), (1, true), (1, true), (2, true), (2, true), (3, true), (3, true), (4, true)])
      (walkML (initML H9471) [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (4, false), (7, false), (5, false), (0, true), (1, true), (2, true), (3, true), (6, true), (9, false), (8, false), (0, true), (1, true), (1, true), (2, true), (2, true), (3, true), (3, true), (4, true)])
      (walkML (initML T9471) [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (4, false), (7, false), (5, false), (0, true), (1, true), (2, true), (3, true), (6, true), (9, false), (8, false), (0, true), (1, true), (1, true), (2, true), (2, true), (3, true), (3, true), (4, true)]) 5 true ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_3 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (4, false)]) 25
      (walkP (mulMask 10 H9471 T9471) [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (4, false)])
      (walkML (initML H9471) [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (4, false)])
      (walkML (initML T9471) [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (4, false)]) pcut_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_6 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true), (4, false), (0, true), (1, true), (2, false), (3, true), (5, true), (7, true), (6, true), (8, true), (9, true)]) 37
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true), (4, false), (0, true), (1, true), (2, false), (3, true), (5, true), (7, true), (6, true), (8, true), (9, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true), (4, false), (0, true), (1, true), (2, false), (3, true), (5, true), (7, true), (6, true), (8, true), (9, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true), (4, false), (0, true), (1, true), (2, false), (3, true), (5, true), (7, true), (6, true), (8, true), (9, true)]) 4 false ptree_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, false), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false), (9, false), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true)]) 44
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, false), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false), (9, false), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, false), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false), (9, false), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, false), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false), (9, false), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true)]) 5 true ptree_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_12 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, true), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false), (9, false), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true)]) 44
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, true), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false), (9, false), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, true), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false), (9, false), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, true), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false), (9, false), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true)]) 5 true ptree_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_15 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, false)]) 28
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, false)]) pcut_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_18 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, true), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false)]) 27
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, true), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, true), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, true), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false)]) 9 true ptree_18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_21 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true), (5, false), (7, false), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true), (4, false), (3, false)]) 29
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true), (5, false), (7, false), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true), (4, false), (3, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true), (5, false), (7, false), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true), (4, false), (3, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true), (5, false), (7, false), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true), (4, false), (3, false)]) 5 true ptree_21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_24 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true), (5, false), (7, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, true), (3, false), (5, true), (7, true), (0, true), (1, true), (2, true), (4, true), (6, true)]) 36
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true), (5, false), (7, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, true), (3, false), (5, true), (7, true), (0, true), (1, true), (2, true), (4, true), (6, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true), (5, false), (7, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, true), (3, false), (5, true), (7, true), (0, true), (1, true), (2, true), (4, true), (6, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true), (5, false), (7, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, true), (3, false), (5, true), (7, true), (0, true), (1, true), (2, true), (4, true), (6, true)]) 8 false ptree_24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_27 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false)]) 15
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false)]) pcut_27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_30 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true), (5, false), (8, true), (0, true), (1, false), (6, true), (5, true), (9, true), (7, true), (0, true), (2, false), (6, true), (8, true), (9, true), (3, false), (7, false), (1, false), (2, false), (8, true), (5, false)]) 27
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true), (5, false), (8, true), (0, true), (1, false), (6, true), (5, true), (9, true), (7, true), (0, true), (2, false), (6, true), (8, true), (9, true), (3, false), (7, false), (1, false), (2, false), (8, true), (5, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true), (5, false), (8, true), (0, true), (1, false), (6, true), (5, true), (9, true), (7, true), (0, true), (2, false), (6, true), (8, true), (9, true), (3, false), (7, false), (1, false), (2, false), (8, true), (5, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true), (5, false), (8, true), (0, true), (1, false), (6, true), (5, true), (9, true), (7, true), (0, true), (2, false), (6, true), (8, true), (9, true), (3, false), (7, false), (1, false), (2, false), (8, true), (5, false)]) pcut_30 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_33 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true)]) 8
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true)]) pcut_33 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_36 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false), (4, true), (0, false), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (4, false)]) 25
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false), (4, true), (0, false), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (4, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false), (4, true), (0, false), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (4, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false), (4, true), (0, false), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (4, false)]) pcut_36 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_39 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false)]) 7
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false)]) pcut_39 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_42 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, false), (7, false), (1, false), (2, true), (8, false), (5, false), (9, false)]) 28
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, false), (7, false), (1, false), (2, true), (8, false), (5, false), (9, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, false), (7, false), (1, false), (2, true), (8, false), (5, false), (9, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, false), (7, false), (1, false), (2, true), (8, false), (5, false), (9, false)]) pcut_42 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_45 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true), (8, false), (5, false), (1, false), (2, true), (7, false)]) 27
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true), (8, false), (5, false), (1, false), (2, true), (7, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true), (8, false), (5, false), (1, false), (2, true), (7, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true), (8, false), (5, false), (1, false), (2, true), (7, false)]) pcut_45 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_48 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true)]) 6
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true)]) pcut_48 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_51 :
    checkCutNonHoles allOrds_9471 faces_9471 (walkB rootBox [(0, true)]) 1
      (walkP (mulMask 10 H9471 T9471) [(0, true)])
      (walkML (initML H9471) [(0, true)])
      (walkML (initML T9471) [(0, true)]) pcut_51 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9471
