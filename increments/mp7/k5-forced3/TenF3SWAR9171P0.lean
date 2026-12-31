import TenF3SWAR9171Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9171

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (5, false), (4, true), (1, true), (3, true), (6, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, true), (9, true)]) 19
      (walkP (mulMask 10 H9171 T9171) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (5, false), (4, true), (1, true), (3, true), (6, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, true), (9, true)])
      (walkML (initML H9171) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (5, false), (4, true), (1, true), (3, true), (6, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, true), (9, true)])
      (walkML (initML T9171) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (5, false), (4, true), (1, true), (3, true), (6, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, true), (9, true)]) 4 false ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_4 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, false), (0, true), (1, true), (6, true), (4, true)]) 5
      (walkP (mulMask 10 H9171 T9171) [(0, false), (0, true), (1, true), (6, true), (4, true)])
      (walkML (initML H9171) [(0, false), (0, true), (1, true), (6, true), (4, true)])
      (walkML (initML T9171) [(0, false), (0, true), (1, true), (6, true), (4, true)]) 5 false ptree_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_8 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (3, true), (0, true), (1, true), (4, true), (6, true), (9, true), (5, true)]) 13
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (3, true), (0, true), (1, true), (4, true), (6, true), (9, true), (5, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (3, true), (0, true), (1, true), (4, true), (6, true), (9, true), (5, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (3, true), (0, true), (1, true), (4, true), (6, true), (9, true), (5, true)]) pcut_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_12 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, false), (7, true), (4, true), (3, false), (3, false), (5, true), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (5, true), (7, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, true), (7, true), (9, true), (2, false)]) 35
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, false), (7, true), (4, true), (3, false), (3, false), (5, true), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (5, true), (7, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, true), (7, true), (9, true), (2, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, false), (7, true), (4, true), (3, false), (3, false), (5, true), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (5, true), (7, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, true), (7, true), (9, true), (2, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, false), (7, true), (4, true), (3, false), (3, false), (5, true), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (5, true), (7, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, true), (7, true), (9, true), (2, false)]) pcut_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_16 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, true), (1, false), (3, false), (3, false), (4, true), (4, true), (4, true), (5, true), (2, false), (3, false), (7, true), (7, true), (9, true), (9, true), (0, true)]) 24
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, true), (1, false), (3, false), (3, false), (4, true), (4, true), (4, true), (5, true), (2, false), (3, false), (7, true), (7, true), (9, true), (9, true), (0, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, true), (1, false), (3, false), (3, false), (4, true), (4, true), (4, true), (5, true), (2, false), (3, false), (7, true), (7, true), (9, true), (9, true), (0, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, true), (1, false), (3, false), (3, false), (4, true), (4, true), (4, true), (5, true), (2, false), (3, false), (7, true), (7, true), (9, true), (9, true), (0, true)]) pcut_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_20 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false)]) 7
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false)]) pcut_20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_24 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false)]) 26
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false)]) 2 true ptree_24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_28 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false), (2, false), (8, false)]) 28
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false), (2, false), (8, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false), (2, false), (8, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false), (2, false), (8, false)]) pcut_28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_32 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, false), (0, false), (1, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true), (2, false)]) 37
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, false), (0, false), (1, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true), (2, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, false), (0, false), (1, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true), (2, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, false), (0, false), (1, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true), (2, false)]) 8 true ptree_32 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_36 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false)]) 26
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false)]) 2 true ptree_36 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_40 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true)]) 9
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true)]) pcut_40 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_44 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, false), (4, true), (3, false), (7, true), (3, false), (5, true), (7, true), (8, false), (9, true), (9, true), (1, false), (3, false), (4, true), (8, false), (9, true), (0, true), (6, true), (3, false), (4, true), (5, true), (7, true), (8, false), (9, true)]) 29
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, false), (4, true), (3, false), (7, true), (3, false), (5, true), (7, true), (8, false), (9, true), (9, true), (1, false), (3, false), (4, true), (8, false), (9, true), (0, true), (6, true), (3, false), (4, true), (5, true), (7, true), (8, false), (9, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, false), (4, true), (3, false), (7, true), (3, false), (5, true), (7, true), (8, false), (9, true), (9, true), (1, false), (3, false), (4, true), (8, false), (9, true), (0, true), (6, true), (3, false), (4, true), (5, true), (7, true), (8, false), (9, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, false), (4, true), (3, false), (7, true), (3, false), (5, true), (7, true), (8, false), (9, true), (9, true), (1, false), (3, false), (4, true), (8, false), (9, true), (0, true), (6, true), (3, false), (4, true), (5, true), (7, true), (8, false), (9, true)]) 1 true ptree_44 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_48 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, true), (6, true), (3, false), (4, true), (5, false), (7, true), (8, false), (9, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, false), (7, true), (8, false)]) 37
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, true), (6, true), (3, false), (4, true), (5, false), (7, true), (8, false), (9, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, false), (7, true), (8, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, true), (6, true), (3, false), (4, true), (5, false), (7, true), (8, false), (9, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, false), (7, true), (8, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, true), (6, true), (3, false), (4, true), (5, false), (7, true), (8, false), (9, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, false), (7, true), (8, false)]) 2 false ptree_48 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_52 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true)]) 7
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true)]) pcut_52 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_56 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (5, true), (8, true), (1, true), (3, true), (7, true), (9, true), (4, false)]) 20
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (5, true), (8, true), (1, true), (3, true), (7, true), (9, true), (4, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (5, true), (8, true), (1, true), (3, true), (7, true), (9, true), (4, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (5, true), (8, true), (1, true), (3, true), (7, true), (9, true), (4, false)]) 5 false ptree_56 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_60 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true)]) 8
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true)]) pcut_60 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_64 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false), (7, false), (5, false)]) 10
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false), (7, false), (5, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false), (7, false), (5, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false), (7, false), (5, false)]) pcut_64 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_68 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true)]) 3
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true)]) pcut_68 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9171
