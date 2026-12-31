import TenF3SWAR4825Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR4825

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_5 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true), (2, true), (3, true), (5, true), (7, true), (8, false), (9, true)]) 24
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true), (2, true), (3, true), (5, true), (7, true), (8, false), (9, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true), (2, true), (3, true), (5, true), (7, true), (8, false), (9, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true), (2, true), (3, true), (5, true), (7, true), (8, false), (9, true)]) 4 true ptree_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_11 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (6, false), (7, true), (4, true), (8, false)]) 8
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, false), (6, false), (7, true), (4, true), (8, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, false), (6, false), (7, true), (4, true), (8, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, false), (6, false), (7, true), (4, true), (8, false)]) pcut_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_17 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (6, true), (8, true)]) 6
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, false), (6, true), (8, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, false), (6, true), (8, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, false), (6, true), (8, true)]) 4 false ptree_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_23 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, false), (5, true), (6, true), (0, false), (1, false), (7, false), (7, false), (8, true), (9, false), (1, false), (2, true), (5, true), (6, true), (7, false), (0, true), (5, true), (3, true), (1, false), (2, true), (4, false), (6, true), (7, false), (8, true)]) 30
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, false), (5, true), (6, true), (0, false), (1, false), (7, false), (7, false), (8, true), (9, false), (1, false), (2, true), (5, true), (6, true), (7, false), (0, true), (5, true), (3, true), (1, false), (2, true), (4, false), (6, true), (7, false), (8, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, false), (5, true), (6, true), (0, false), (1, false), (7, false), (7, false), (8, true), (9, false), (1, false), (2, true), (5, true), (6, true), (7, false), (0, true), (5, true), (3, true), (1, false), (2, true), (4, false), (6, true), (7, false), (8, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, false), (5, true), (6, true), (0, false), (1, false), (7, false), (7, false), (8, true), (9, false), (1, false), (2, true), (5, true), (6, true), (7, false), (0, true), (5, true), (3, true), (1, false), (2, true), (4, false), (6, true), (7, false), (8, true)]) 9 true ptree_23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_29 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, true), (9, true), (6, false), (0, false), (3, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (8, true)]) 37
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, true), (9, true), (6, false), (0, false), (3, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (8, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, true), (9, true), (6, false), (0, false), (3, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (8, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, true), (9, true), (6, false), (0, false), (3, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (8, true)]) 6 false ptree_29 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_35 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false)]) 10
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false)]) pcut_35 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_41 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false), (5, true), (9, false), (1, false), (6, true), (7, false), (2, false), (4, false), (5, false), (0, true), (1, false), (3, true), (4, false), (7, false), (8, true)]) 23
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false), (5, true), (9, false), (1, false), (6, true), (7, false), (2, false), (4, false), (5, false), (0, true), (1, false), (3, true), (4, false), (7, false), (8, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false), (5, true), (9, false), (1, false), (6, true), (7, false), (2, false), (4, false), (5, false), (0, true), (1, false), (3, true), (4, false), (7, false), (8, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false), (5, true), (9, false), (1, false), (6, true), (7, false), (2, false), (4, false), (5, false), (0, true), (1, false), (3, true), (4, false), (7, false), (8, true)]) 2 false ptree_41 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_47 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (7, false)]) 17
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (7, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (7, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (7, false)]) pcut_47 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_53 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false), (9, true), (8, true), (2, false), (5, false), (0, true), (3, true), (4, false), (7, false), (8, true), (2, true), (0, true), (1, false), (3, true), (4, false), (6, false), (7, false)]) 32
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false), (9, true), (8, true), (2, false), (5, false), (0, true), (3, true), (4, false), (7, false), (8, true), (2, true), (0, true), (1, false), (3, true), (4, false), (6, false), (7, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false), (9, true), (8, true), (2, false), (5, false), (0, true), (3, true), (4, false), (7, false), (8, true), (2, true), (0, true), (1, false), (3, true), (4, false), (6, false), (7, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false), (9, true), (8, true), (2, false), (5, false), (0, true), (3, true), (4, false), (7, false), (8, true), (2, true), (0, true), (1, false), (3, true), (4, false), (6, false), (7, false)]) 5 false ptree_53 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_59 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false), (0, false), (7, false), (8, false), (3, false), (1, false), (2, true), (5, true), (7, false), (0, true), (5, true), (3, true), (1, false), (2, true), (4, false), (6, true), (7, false), (8, false), (9, true), (0, false), (3, false), (9, false), (1, false), (2, true), (2, true), (4, false), (1, false), (2, true), (4, false), (4, false), (5, true), (5, true), (5, true), (6, true), (6, true)]) 47
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false), (0, false), (7, false), (8, false), (3, false), (1, false), (2, true), (5, true), (7, false), (0, true), (5, true), (3, true), (1, false), (2, true), (4, false), (6, true), (7, false), (8, false), (9, true), (0, false), (3, false), (9, false), (1, false), (2, true), (2, true), (4, false), (1, false), (2, true), (4, false), (4, false), (5, true), (5, true), (5, true), (6, true), (6, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false), (0, false), (7, false), (8, false), (3, false), (1, false), (2, true), (5, true), (7, false), (0, true), (5, true), (3, true), (1, false), (2, true), (4, false), (6, true), (7, false), (8, false), (9, true), (0, false), (3, false), (9, false), (1, false), (2, true), (2, true), (4, false), (1, false), (2, true), (4, false), (4, false), (5, true), (5, true), (5, true), (6, true), (6, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false), (0, false), (7, false), (8, false), (3, false), (1, false), (2, true), (5, true), (7, false), (0, true), (5, true), (3, true), (1, false), (2, true), (4, false), (6, true), (7, false), (8, false), (9, true), (0, false), (3, false), (9, false), (1, false), (2, true), (2, true), (4, false), (1, false), (2, true), (4, false), (4, false), (5, true), (5, true), (5, true), (6, true), (6, true)]) 6 true ptree_59 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_65 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true)]) 8
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true)]) 5 false ptree_65 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_71 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false), (0, true), (8, true)]) 17
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false), (0, true), (8, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false), (0, true), (8, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false), (0, true), (8, true)]) pcut_71 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_77 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, false), (2, true), (7, true), (8, false), (9, true), (6, true), (3, true), (0, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (8, false)]) 37
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, false), (2, true), (7, true), (8, false), (9, true), (6, true), (3, true), (0, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (8, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, false), (2, true), (7, true), (8, false), (9, true), (6, true), (3, true), (0, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (8, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, false), (2, true), (7, true), (8, false), (9, true), (6, true), (3, true), (0, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (8, false)]) 6 false ptree_77 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_83 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, true), (6, true), (0, false), (3, false)]) 30
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, true), (6, true), (0, false), (3, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, true), (6, true), (0, false), (3, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, true), (6, true), (0, false), (3, false)]) pcut_83 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_89 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true)]) 7
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true)]) 7 false ptree_89 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_95 :
    checkCutNonHoles allOrds_4825 faces_4825 rootBox 0 (mulMask 10 H4825 T4825) (initML H4825) (initML T4825) pcut_95 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR4825
