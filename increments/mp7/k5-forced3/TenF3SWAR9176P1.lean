import TenF3SWAR9176Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9176

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_1 :
    checkCutNonHoles allOrds_9176 faces_9176 (walkB rootBox [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (4, true), (5, false), (1, true), (3, true), (6, true), (5, true)]) 12
      (walkP (mulMask 10 H9176 T9176) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (4, true), (5, false), (1, true), (3, true), (6, true), (5, true)])
      (walkML (initML H9176) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (4, true), (5, false), (1, true), (3, true), (6, true), (5, true)])
      (walkML (initML T9176) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (4, true), (5, false), (1, true), (3, true), (6, true), (5, true)]) pcut_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_4 :
    checkCutNonHoles allOrds_9176 faces_9176 (walkB rootBox [(0, false), (0, true)]) 2
      (walkP (mulMask 10 H9176 T9176) [(0, false), (0, true)])
      (walkML (initML H9176) [(0, false), (0, true)])
      (walkML (initML T9176) [(0, false), (0, true)]) pcut_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_7 :
    checkCutNonHoles allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, false), (7, true), (4, true), (3, false), (3, false), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (7, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, true), (7, true), (9, true), (2, false)]) 35
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, false), (7, true), (4, true), (3, false), (3, false), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (7, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, true), (7, true), (9, true), (2, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, false), (7, true), (4, true), (3, false), (3, false), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (7, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, true), (7, true), (9, true), (2, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, false), (7, true), (4, true), (3, false), (3, false), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (7, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, true), (7, true), (9, true), (2, false)]) pcut_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, true), (4, true), (3, false), (3, false), (4, true), (7, true), (7, true), (9, true), (1, false), (2, false), (3, false), (4, true), (9, true), (0, true), (2, false), (3, false), (4, true), (7, true)]) 29
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, true), (4, true), (3, false), (3, false), (4, true), (7, true), (7, true), (9, true), (1, false), (2, false), (3, false), (4, true), (9, true), (0, true), (2, false), (3, false), (4, true), (7, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, true), (4, true), (3, false), (3, false), (4, true), (7, true), (7, true), (9, true), (1, false), (2, false), (3, false), (4, true), (9, true), (0, true), (2, false), (3, false), (4, true), (7, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, true), (4, true), (3, false), (3, false), (4, true), (7, true), (7, true), (9, true), (1, false), (2, false), (3, false), (4, true), (9, true), (0, true), (2, false), (3, false), (4, true), (7, true)]) 1 true ptree_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_13 :
    checkCutNonHoles allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true)]) 9
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true)]) pcut_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_16 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false), (2, false)]) 27
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false), (2, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false), (2, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false), (2, false)]) 8 true ptree_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_19 :
    checkCutNonHoles allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false)]) 17
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false)]) pcut_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_22 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false)]) 26
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false)]) 2 true ptree_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_25 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, false), (0, false), (1, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true), (2, false)]) 37
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, false), (0, false), (1, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true), (2, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, false), (0, false), (1, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true), (2, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, false), (0, false), (1, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true), (2, false)]) 8 true ptree_25 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_28 :
    checkCutNonHoles allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, true)]) 28
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, true)]) pcut_28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_31 :
    checkCutNonHoles allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false)]) 16
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false)]) pcut_31 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_34 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false)]) 7
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false)]) 7 false ptree_34 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_37 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, false), (6, true), (4, true), (8, true), (3, true), (0, false), (1, true), (1, true), (3, true), (6, true), (4, true), (3, true)]) 20
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, false), (6, true), (4, true), (8, true), (3, true), (0, false), (1, true), (1, true), (3, true), (6, true), (4, true), (3, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, false), (6, true), (4, true), (8, true), (3, true), (0, false), (1, true), (1, true), (3, true), (6, true), (4, true), (3, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, false), (6, true), (4, true), (8, true), (3, true), (0, false), (1, true), (1, true), (3, true), (6, true), (4, true), (3, true)]) 5 false ptree_37 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_40 :
    checkCutNonHoles allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, true), (3, false), (7, true), (0, false), (1, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true)]) 21
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, true), (3, false), (7, true), (0, false), (1, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, true), (3, false), (7, true), (0, false), (1, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, true), (3, false), (7, true), (0, false), (1, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true)]) pcut_40 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_43 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, false), (4, true), (7, true), (1, true), (3, false), (5, false), (8, false), (9, true), (6, true), (0, true), (1, false), (6, false), (4, true), (5, false), (7, true), (8, false)]) 37
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, false), (4, true), (7, true), (1, true), (3, false), (5, false), (8, false), (9, true), (6, true), (0, true), (1, false), (6, false), (4, true), (5, false), (7, true), (8, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, false), (4, true), (7, true), (1, true), (3, false), (5, false), (8, false), (9, true), (6, true), (0, true), (1, false), (6, false), (4, true), (5, false), (7, true), (8, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, false), (4, true), (7, true), (1, true), (3, false), (5, false), (8, false), (9, true), (6, true), (0, true), (1, false), (6, false), (4, true), (5, false), (7, true), (8, false)]) 2 false ptree_43 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_46 :
    checkCutNonHoles allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, false)]) 22
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, false)]) pcut_46 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_49 :
    checkCutNonHoles allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true)]) 6
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true)]) pcut_49 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_52 :
    checkCutNonHoles allOrds_9176 faces_9176 rootBox 0 (mulMask 10 H9176 T9176) (initML H9176) (initML T9176) pcut_52 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9176
