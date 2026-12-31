import TenF3SWAR9176Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9176

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_2 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, false), (0, true), (1, true), (6, true), (4, true)]) 5
      (walkP (mulMask 10 H9176 T9176) [(0, false), (0, true), (1, true), (6, true), (4, true)])
      (walkML (initML H9176) [(0, false), (0, true), (1, true), (6, true), (4, true)])
      (walkML (initML T9176) [(0, false), (0, true), (1, true), (6, true), (4, true)]) 5 true ptree_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_5 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, false)]) 5
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, false)]) 8 false ptree_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, false), (7, true), (4, true), (3, false), (3, false), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (7, true)]) 26
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, false), (7, true), (4, true), (3, false), (3, false), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (7, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, false), (7, true), (4, true), (3, false), (3, false), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (7, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, false), (7, true), (4, true), (3, false), (3, false), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (7, true)]) 1 false ptree_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_11 :
    checkCutNonHoles allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, true), (4, true), (3, false), (3, false), (4, true), (7, true), (7, true), (9, true), (1, false), (2, false), (3, false), (4, true), (9, true), (0, true)]) 25
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, true), (4, true), (3, false), (3, false), (4, true), (7, true), (7, true), (9, true), (1, false), (2, false), (3, false), (4, true), (9, true), (0, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, true), (4, true), (3, false), (3, false), (4, true), (7, true), (7, true), (9, true), (1, false), (2, false), (3, false), (4, true), (9, true), (0, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, true), (4, true), (3, false), (3, false), (4, true), (7, true), (7, true), (9, true), (1, false), (2, false), (3, false), (4, true), (9, true), (0, true)]) pcut_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_14 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false)]) 6
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false)]) 6 true ptree_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_17 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false)]) 26
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false)]) 2 true ptree_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_20 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false), (2, false), (8, false), (0, true), (1, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true)]) 36
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false), (2, false), (8, false), (0, true), (1, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false), (2, false), (8, false), (0, true), (1, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false), (2, false), (8, false), (0, true), (1, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true)]) 2 false ptree_20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_23 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true)]) 25
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true)]) 2 true ptree_23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_26 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, false), (0, false), (1, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true)]) 36
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, false), (0, false), (1, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, false), (0, false), (1, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, false), (0, false), (1, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true)]) 2 true ptree_26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_29 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false)]) 26
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false)]) 2 true ptree_29 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_32 :
    checkCutNonHoles allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false)]) 11
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false)]) pcut_32 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_35 :
    checkCutNonHoles allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false)]) 6
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false)]) pcut_35 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_38 :
    checkCutNonHoles allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, false), (6, true), (4, true), (8, true)]) 12
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, false), (6, true), (4, true), (8, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, false), (6, true), (4, true), (8, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, false), (6, true), (4, true), (8, true)]) pcut_38 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_41 :
    checkCutNonHoles allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, true), (3, false), (7, true)]) 11
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, true), (3, false), (7, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, true), (3, false), (7, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, true), (3, false), (7, true)]) pcut_41 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_44 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, true), (6, true), (3, false), (4, true), (5, false), (7, true), (8, false), (9, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, false), (7, true), (8, false)]) 37
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, true), (6, true), (3, false), (4, true), (5, false), (7, true), (8, false), (9, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, false), (7, true), (8, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, true), (6, true), (3, false), (4, true), (5, false), (7, true), (8, false), (9, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, false), (7, true), (8, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, true), (6, true), (3, false), (4, true), (5, false), (7, true), (8, false), (9, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, false), (7, true), (8, false)]) 2 false ptree_44 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_47 :
    checkCutNonHoles allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false), (4, true)]) 18
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false), (4, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false), (4, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false), (4, true)]) pcut_47 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_50 :
    checkCutNonHoles allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false)]) 4
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false)]) pcut_50 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9176
