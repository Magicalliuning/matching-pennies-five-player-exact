import TenF3SWAR4825Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR4825

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_3 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, false), (1, false)]) 2
      (walkP (mulMask 10 H4825 T4825) [(0, false), (1, false)])
      (walkML (initML H4825) [(0, false), (1, false)])
      (walkML (initML T4825) [(0, false), (1, false)]) 8 false ptree_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_9 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, false), (2, true)]) 4
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, false), (2, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, false), (2, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, false), (2, true)]) pcut_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_15 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (6, true), (8, false), (2, true), (5, true), (9, true), (0, true), (3, false), (7, true), (1, true), (8, true), (0, true), (5, true), (7, true), (1, false), (9, true)]) 19
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, false), (6, true), (8, false), (2, true), (5, true), (9, true), (0, true), (3, false), (7, true), (1, true), (8, true), (0, true), (5, true), (7, true), (1, false), (9, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, false), (6, true), (8, false), (2, true), (5, true), (9, true), (0, true), (3, false), (7, true), (1, true), (8, true), (0, true), (5, true), (7, true), (1, false), (9, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, false), (6, true), (8, false), (2, true), (5, true), (9, true), (0, true), (3, false), (7, true), (1, true), (8, true), (0, true), (5, true), (7, true), (1, false), (9, true)]) 2 true ptree_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_21 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, false), (3, true)]) 6
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, false), (3, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, false), (3, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, false), (3, true)]) 6 true ptree_21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_27 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, false), (2, true), (4, true), (7, true), (8, true)]) 25
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, false), (2, true), (4, true), (7, true), (8, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, false), (2, true), (4, true), (7, true), (8, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, false), (2, true), (4, true), (7, true), (8, true)]) 3 true ptree_27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_33 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true), (3, true)]) 23
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true), (3, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true), (3, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true), (3, true)]) pcut_33 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_39 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false), (5, true), (9, false), (1, false), (6, true), (7, false), (2, false), (4, false), (5, false), (0, true), (1, false), (3, true), (4, false), (7, false), (8, true), (2, true), (3, true), (5, true), (0, true), (1, false), (4, false), (6, true), (7, false), (8, true)]) 32
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false), (5, true), (9, false), (1, false), (6, true), (7, false), (2, false), (4, false), (5, false), (0, true), (1, false), (3, true), (4, false), (7, false), (8, true), (2, true), (3, true), (5, true), (0, true), (1, false), (4, false), (6, true), (7, false), (8, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false), (5, true), (9, false), (1, false), (6, true), (7, false), (2, false), (4, false), (5, false), (0, true), (1, false), (3, true), (4, false), (7, false), (8, true), (2, true), (3, true), (5, true), (0, true), (1, false), (4, false), (6, true), (7, false), (8, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false), (5, true), (9, false), (1, false), (6, true), (7, false), (2, false), (4, false), (5, false), (0, true), (1, false), (3, true), (4, false), (7, false), (8, true), (2, true), (3, true), (5, true), (0, true), (1, false), (4, false), (6, true), (7, false), (8, true)]) 9 true ptree_39 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_45 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (9, true), (0, true), (8, true)]) 25
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (9, true), (0, true), (8, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (9, true), (0, true), (8, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (9, true), (0, true), (8, true)]) 2 false ptree_45 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_51 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false), (9, true), (8, true), (2, false), (5, false), (0, true), (3, true), (4, false), (7, false), (8, true), (2, false), (0, true), (1, false), (3, true), (4, false), (6, false), (7, false)]) 32
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false), (9, true), (8, true), (2, false), (5, false), (0, true), (3, true), (4, false), (7, false), (8, true), (2, false), (0, true), (1, false), (3, true), (4, false), (6, false), (7, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false), (9, true), (8, true), (2, false), (5, false), (0, true), (3, true), (4, false), (7, false), (8, true), (2, false), (0, true), (1, false), (3, true), (4, false), (6, false), (7, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false), (9, true), (8, true), (2, false), (5, false), (0, true), (3, true), (4, false), (7, false), (8, true), (2, false), (0, true), (1, false), (3, true), (4, false), (6, false), (7, false)]) 5 true ptree_51 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_57 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false), (0, false), (7, false), (8, false), (3, false), (1, false), (2, true), (5, true), (7, false), (0, false), (2, true), (5, true), (6, true), (3, true), (1, false), (4, false), (7, false), (8, false)]) 30
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false), (0, false), (7, false), (8, false), (3, false), (1, false), (2, true), (5, true), (7, false), (0, false), (2, true), (5, true), (6, true), (3, true), (1, false), (4, false), (7, false), (8, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false), (0, false), (7, false), (8, false), (3, false), (1, false), (2, true), (5, true), (7, false), (0, false), (2, true), (5, true), (6, true), (3, true), (1, false), (4, false), (7, false), (8, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false), (0, false), (7, false), (8, false), (3, false), (1, false), (2, true), (5, true), (7, false), (0, false), (2, true), (5, true), (6, true), (3, true), (1, false), (4, false), (7, false), (8, false)]) 9 true ptree_57 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_63 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true)]) 10
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true)]) 9 true ptree_63 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_69 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false), (0, true), (8, true), (2, false), (6, false), (7, false), (3, true), (5, false), (6, false), (9, true), (8, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, false), (9, true), (7, true), (0, false), (2, false), (7, false), (1, false), (1, false), (3, true), (3, true), (3, true), (4, false), (5, false), (5, false), (6, false), (6, false), (8, true)]) 47
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false), (0, true), (8, true), (2, false), (6, false), (7, false), (3, true), (5, false), (6, false), (9, true), (8, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, false), (9, true), (7, true), (0, false), (2, false), (7, false), (1, false), (1, false), (3, true), (3, true), (3, true), (4, false), (5, false), (5, false), (6, false), (6, false), (8, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false), (0, true), (8, true), (2, false), (6, false), (7, false), (3, true), (5, false), (6, false), (9, true), (8, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, false), (9, true), (7, true), (0, false), (2, false), (7, false), (1, false), (1, false), (3, true), (3, true), (3, true), (4, false), (5, false), (5, false), (6, false), (6, false), (8, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false), (0, true), (8, true), (2, false), (6, false), (7, false), (3, true), (5, false), (6, false), (9, true), (8, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, false), (9, true), (7, true), (0, false), (2, false), (7, false), (1, false), (1, false), (3, true), (3, true), (3, true), (4, false), (5, false), (5, false), (6, false), (6, false), (8, true)]) 8 true ptree_69 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_75 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, false), (2, true), (4, true), (7, true), (3, true), (8, false), (9, true), (6, true), (0, true), (3, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true)]) 36
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, false), (2, true), (4, true), (7, true), (3, true), (8, false), (9, true), (6, true), (0, true), (3, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, false), (2, true), (4, true), (7, true), (3, true), (8, false), (9, true), (6, true), (0, true), (3, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, false), (2, true), (4, true), (7, true), (3, true), (8, false), (9, true), (6, true), (0, true), (3, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true)]) 8 false ptree_75 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_81 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, true), (6, false), (0, false), (3, false), (9, false)]) 31
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, true), (6, false), (0, false), (3, false), (9, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, true), (6, false), (0, false), (3, false), (9, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, true), (6, false), (0, false), (3, false), (9, false)]) pcut_81 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_87 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false)]) 11
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false)]) pcut_87 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_93 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true)]) 3
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true)]) pcut_93 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR4825
