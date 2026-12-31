import TenF3SWAR9176Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9176

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (4, true), (5, false), (1, true), (3, true), (6, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (9, true)]) 18
      (walkP (mulMask 10 H9176 T9176) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (4, true), (5, false), (1, true), (3, true), (6, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (9, true)])
      (walkML (initML H9176) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (4, true), (5, false), (1, true), (3, true), (6, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (9, true)])
      (walkML (initML T9176) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (4, true), (5, false), (1, true), (3, true), (6, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (9, true)]) 4 true ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_3 :
    checkCutNonHoles allOrds_9176 faces_9176 (walkB rootBox [(0, false), (0, true), (1, true), (6, true), (4, false)]) 5
      (walkP (mulMask 10 H9176 T9176) [(0, false), (0, true), (1, true), (6, true), (4, false)])
      (walkML (initML H9176) [(0, false), (0, true), (1, true), (6, true), (4, false)])
      (walkML (initML T9176) [(0, false), (0, true), (1, true), (6, true), (4, false)]) pcut_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_6 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, false), (7, true), (4, true), (3, false), (3, false), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (7, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, true), (7, true), (9, true), (2, false), (2, false)]) 36
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, false), (7, true), (4, true), (3, false), (3, false), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (7, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, true), (7, true), (9, true), (2, false), (2, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, false), (7, true), (4, true), (3, false), (3, false), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (7, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, true), (7, true), (9, true), (2, false), (2, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, false), (7, true), (4, true), (3, false), (3, false), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (7, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, true), (7, true), (9, true), (2, false), (2, false)]) 2 false ptree_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, false), (7, true), (4, true), (3, false), (3, false), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true)]) 22
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, false), (7, true), (4, true), (3, false), (3, false), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, false), (7, true), (4, true), (3, false), (3, false), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, false), (7, true), (4, true), (3, false), (3, false), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true)]) 0 false ptree_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_12 :
    checkCutNonHoles allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, false)]) 12
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, false)]) pcut_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_15 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false), (2, false), (8, false), (1, true), (0, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true)]) 36
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false), (2, false), (8, false), (1, true), (0, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false), (2, false), (8, false), (1, true), (0, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false), (2, false), (8, false), (1, true), (0, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true)]) 2 false ptree_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_18 :
    checkCutNonHoles allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false)]) 26
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false)]) pcut_18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_21 :
    checkCutNonHoles allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false), (2, false), (8, false)]) 28
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false), (2, false), (8, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false), (2, false), (8, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false), (2, false), (8, false)]) pcut_21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_24 :
    checkCutNonHoles allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false)]) 23
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false)]) pcut_24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_27 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, true), (0, false), (1, false), (6, false), (2, false), (3, false), (4, true), (5, false), (7, true), (9, true)]) 37
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, true), (0, false), (1, false), (6, false), (2, false), (3, false), (4, true), (5, false), (7, true), (9, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, true), (0, false), (1, false), (6, false), (2, false), (3, false), (4, true), (5, false), (7, true), (9, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, true), (0, false), (1, false), (6, false), (2, false), (3, false), (4, true), (5, false), (7, true), (9, true)]) 8 false ptree_27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_30 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true)]) 25
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true)]) 2 true ptree_30 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_33 :
    checkCutNonHoles allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true)]) 9
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true)]) pcut_33 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_36 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, false), (6, true), (4, true), (8, true), (3, true), (0, false), (1, true), (1, true), (3, true), (6, true), (4, false), (8, false), (0, false), (2, true), (3, true), (9, true)]) 24
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, false), (6, true), (4, true), (8, true), (3, true), (0, false), (1, true), (1, true), (3, true), (6, true), (4, false), (8, false), (0, false), (2, true), (3, true), (9, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, false), (6, true), (4, true), (8, true), (3, true), (0, false), (1, true), (1, true), (3, true), (6, true), (4, false), (8, false), (0, false), (2, true), (3, true), (9, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, false), (6, true), (4, true), (8, true), (3, true), (0, false), (1, true), (1, true), (3, true), (6, true), (4, false), (8, false), (0, false), (2, true), (3, true), (9, true)]) 5 true ptree_36 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_39 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, true), (3, false), (7, true), (0, false), (1, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, true), (6, true), (3, false), (4, true), (5, true), (7, true), (8, false), (9, true)]) 29
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, true), (3, false), (7, true), (0, false), (1, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, true), (6, true), (3, false), (4, true), (5, true), (7, true), (8, false), (9, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, true), (3, false), (7, true), (0, false), (1, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, true), (6, true), (3, false), (4, true), (5, true), (7, true), (8, false), (9, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, true), (3, false), (7, true), (0, false), (1, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, true), (6, true), (3, false), (4, true), (5, true), (7, true), (8, false), (9, true)]) 1 true ptree_39 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_42 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false)]) 7
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false)]) 5 false ptree_42 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_45 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, true), (6, true), (3, false), (4, true), (5, false), (7, true), (8, false), (9, true)]) 29
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, true), (6, true), (3, false), (4, true), (5, false), (7, true), (8, false), (9, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, true), (6, true), (3, false), (4, true), (5, false), (7, true), (8, false), (9, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, true), (6, true), (3, false), (4, true), (5, false), (7, true), (8, false), (9, true)]) 1 false ptree_45 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_48 :
    checkCutNonHoles allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false)]) 10
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false)]) pcut_48 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_51 :
    checkCutNonHoles allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true)]) 3
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true)]) pcut_51 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9176
