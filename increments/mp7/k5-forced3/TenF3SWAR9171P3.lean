import TenF3SWAR9171Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9171

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_3 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false)]) 6
      (walkP (mulMask 10 H9171 T9171) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false)])
      (walkML (initML H9171) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false)])
      (walkML (initML T9171) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false)]) pcut_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (3, true), (0, true), (1, true), (4, true), (6, true), (9, true), (5, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, true), (9, true)]) 20
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (3, true), (0, true), (1, true), (4, true), (6, true), (9, true), (5, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, true), (9, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (3, true), (0, true), (1, true), (4, true), (6, true), (9, true), (5, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, true), (9, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (3, true), (0, true), (1, true), (4, true), (6, true), (9, true), (5, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, true), (9, true)]) 3 false ptree_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_11 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, false), (7, true), (4, true), (3, false), (3, false), (5, true), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (5, true), (7, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, true), (7, true), (9, true), (2, false), (2, false)]) 36
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, false), (7, true), (4, true), (3, false), (3, false), (5, true), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (5, true), (7, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, true), (7, true), (9, true), (2, false), (2, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, false), (7, true), (4, true), (3, false), (3, false), (5, true), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (5, true), (7, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, true), (7, true), (9, true), (2, false), (2, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, false), (7, true), (4, true), (3, false), (3, false), (5, true), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (5, true), (7, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, true), (7, true), (9, true), (2, false), (2, false)]) 2 false ptree_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_15 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, true), (1, false), (3, false), (3, false), (4, true), (4, true), (4, true), (5, true), (2, false), (3, false), (7, true), (7, true), (9, true), (9, true), (0, true), (2, false), (3, false), (4, true), (5, true), (7, true)]) 29
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, true), (1, false), (3, false), (3, false), (4, true), (4, true), (4, true), (5, true), (2, false), (3, false), (7, true), (7, true), (9, true), (9, true), (0, true), (2, false), (3, false), (4, true), (5, true), (7, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, true), (1, false), (3, false), (3, false), (4, true), (4, true), (4, true), (5, true), (2, false), (3, false), (7, true), (7, true), (9, true), (9, true), (0, true), (2, false), (3, false), (4, true), (5, true), (7, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, true), (1, false), (3, false), (3, false), (4, true), (4, true), (4, true), (5, true), (2, false), (3, false), (7, true), (7, true), (9, true), (9, true), (0, true), (2, false), (3, false), (4, true), (5, true), (7, true)]) 1 true ptree_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_19 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, true)]) 7
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, true)]) 3 false ptree_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_23 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false), (2, false)]) 27
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false), (2, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false), (2, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true), (2, false), (2, false)]) 8 true ptree_23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_27 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false), (2, false), (8, false), (0, true), (1, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true)]) 36
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false), (2, false), (8, false), (0, true), (1, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false), (2, false), (8, false), (0, true), (1, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false), (2, false), (8, false), (0, true), (1, false), (6, false), (3, false), (4, true), (5, false), (7, true), (9, true)]) 2 false ptree_27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_31 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false)]) 23
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false)]) pcut_31 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_35 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, true)]) 28
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false), (8, true)]) pcut_35 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_39 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false)]) 11
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false)]) pcut_39 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_43 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, false)]) 5
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, false)]) pcut_43 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_47 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, false), (4, true), (7, true), (1, true), (3, false), (5, false), (8, false), (9, true), (6, true), (0, true), (1, false), (6, false), (4, true), (5, false), (7, true), (8, false)]) 37
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, false), (4, true), (7, true), (1, true), (3, false), (5, false), (8, false), (9, true), (6, true), (0, true), (1, false), (6, false), (4, true), (5, false), (7, true), (8, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, false), (4, true), (7, true), (1, true), (3, false), (5, false), (8, false), (9, true), (6, true), (0, true), (1, false), (6, false), (4, true), (5, false), (7, true), (8, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false), (4, true), (7, true), (8, false), (9, true), (0, false), (4, true), (7, true), (1, true), (3, false), (5, false), (8, false), (9, true), (6, true), (0, true), (1, false), (6, false), (4, true), (5, false), (7, true), (8, false)]) 2 false ptree_47 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_51 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false), (4, true)]) 18
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false), (4, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false), (4, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false), (4, true)]) pcut_51 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_55 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, true), (6, false)]) 6
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, false)]) 0 true ptree_55 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_59 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false)]) 11
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false)]) pcut_59 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_63 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false), (7, false), (5, false), (3, true), (9, true), (1, false), (4, true), (5, true)]) 15
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false), (7, false), (5, false), (3, true), (9, true), (1, false), (4, true), (5, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false), (7, false), (5, false), (3, true), (9, true), (1, false), (4, true), (5, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false), (7, false), (5, false), (3, true), (9, true), (1, false), (4, true), (5, true)]) pcut_63 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_67 :
    checkCutNonHoles allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, true)]) 5
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, true)]) pcut_67 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9171
