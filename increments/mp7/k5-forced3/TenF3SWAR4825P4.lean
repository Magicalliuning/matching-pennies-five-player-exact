import TenF3SWAR4825Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR4825

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_4 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true), (2, false), (3, true), (5, true), (7, true)]) 22
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true), (2, false), (3, true), (5, true), (7, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true), (2, false), (3, true), (5, true), (7, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true), (2, false), (3, true), (5, true), (7, true)]) 8 true ptree_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (6, false), (7, true), (4, true), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, false), (5, true), (5, true), (7, true), (9, true)]) 18
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, false), (6, false), (7, true), (4, true), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, false), (5, true), (5, true), (7, true), (9, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, false), (6, false), (7, true), (4, true), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, false), (5, true), (5, true), (7, true), (9, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, false), (6, false), (7, true), (4, true), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, false), (5, true), (5, true), (7, true), (9, true)]) 1 false ptree_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_16 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (6, true), (8, false), (2, true), (5, true), (9, true), (0, true), (3, false), (7, true)]) 12
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, false), (6, true), (8, false), (2, true), (5, true), (9, true), (0, true), (3, false), (7, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, false), (6, true), (8, false), (2, true), (5, true), (9, true), (0, true), (3, false), (7, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, false), (6, true), (8, false), (2, true), (5, true), (9, true), (0, true), (3, false), (7, true)]) pcut_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_22 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, false), (3, false)]) 6
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, false), (3, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, false), (3, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, false), (3, false)]) pcut_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_28 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true), (3, false), (2, true), (7, true), (8, true), (9, true)]) 27
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true), (3, false), (2, true), (7, true), (8, true), (9, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true), (3, false), (2, true), (7, true), (8, true), (9, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true), (3, false), (2, true), (7, true), (8, true), (9, true)]) 6 false ptree_28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_34 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true)]) 20
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true)]) pcut_34 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_40 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false), (5, true), (9, false), (1, false), (6, true), (7, false), (2, false), (4, false), (5, false), (0, true), (1, false), (3, true), (4, false), (7, false), (8, true), (2, true), (3, true)]) 25
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false), (5, true), (9, false), (1, false), (6, true), (7, false), (2, false), (4, false), (5, false), (0, true), (1, false), (3, true), (4, false), (7, false), (8, true), (2, true), (3, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false), (5, true), (9, false), (1, false), (6, true), (7, false), (2, false), (4, false), (5, false), (0, true), (1, false), (3, true), (4, false), (7, false), (8, true), (2, true), (3, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false), (5, true), (9, false), (1, false), (6, true), (7, false), (2, false), (4, false), (5, false), (0, true), (1, false), (3, true), (4, false), (7, false), (8, true), (2, true), (3, true)]) 5 false ptree_40 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_46 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (9, true)]) 23
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (9, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (9, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (7, false), (1, false), (3, true), (5, false), (6, false), (8, true), (9, true)]) 0 false ptree_46 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_52 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false), (9, true), (8, true), (2, false), (5, false), (0, true), (3, true), (4, false), (7, false), (8, true), (2, true), (0, true), (1, false), (3, true), (4, false), (6, false), (7, false), (5, true), (0, true), (0, true), (1, false), (1, false), (2, false), (5, false), (9, false), (0, true), (3, true), (3, true), (3, true), (4, false), (4, false), (6, false), (7, false)]) 48
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false), (9, true), (8, true), (2, false), (5, false), (0, true), (3, true), (4, false), (7, false), (8, true), (2, true), (0, true), (1, false), (3, true), (4, false), (6, false), (7, false), (5, true), (0, true), (0, true), (1, false), (1, false), (2, false), (5, false), (9, false), (0, true), (3, true), (3, true), (3, true), (4, false), (4, false), (6, false), (7, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false), (9, true), (8, true), (2, false), (5, false), (0, true), (3, true), (4, false), (7, false), (8, true), (2, true), (0, true), (1, false), (3, true), (4, false), (6, false), (7, false), (5, true), (0, true), (0, true), (1, false), (1, false), (2, false), (5, false), (9, false), (0, true), (3, true), (3, true), (3, true), (4, false), (4, false), (6, false), (7, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false), (9, true), (8, true), (2, false), (5, false), (0, true), (3, true), (4, false), (7, false), (8, true), (2, true), (0, true), (1, false), (3, true), (4, false), (6, false), (7, false), (5, true), (0, true), (0, true), (1, false), (1, false), (2, false), (5, false), (9, false), (0, true), (3, true), (3, true), (3, true), (4, false), (4, false), (6, false), (7, false)]) 7 false ptree_52 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_58 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false), (0, false), (7, false), (8, false), (3, false), (1, false), (2, true), (5, true), (7, false), (0, true), (5, true), (3, false), (1, false), (2, true), (4, false), (6, true), (7, false), (8, false)]) 30
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false), (0, false), (7, false), (8, false), (3, false), (1, false), (2, true), (5, true), (7, false), (0, true), (5, true), (3, false), (1, false), (2, true), (4, false), (6, true), (7, false), (8, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false), (0, false), (7, false), (8, false), (3, false), (1, false), (2, true), (5, true), (7, false), (0, true), (5, true), (3, false), (1, false), (2, true), (4, false), (6, true), (7, false), (8, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false), (0, false), (7, false), (8, false), (3, false), (1, false), (2, true), (5, true), (7, false), (0, true), (5, true), (3, false), (1, false), (2, true), (4, false), (6, true), (7, false), (8, false)]) 9 true ptree_58 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_64 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false)]) 10
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false)]) pcut_64 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_70 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false), (0, true), (8, true), (2, false), (6, false), (7, false), (3, true), (5, false), (6, false), (9, true), (8, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, false), (9, true)]) 32
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false), (0, true), (8, true), (2, false), (6, false), (7, false), (3, true), (5, false), (6, false), (9, true), (8, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, false), (9, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false), (0, true), (8, true), (2, false), (6, false), (7, false), (3, true), (5, false), (6, false), (9, true), (8, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, false), (9, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false), (0, true), (8, true), (2, false), (6, false), (7, false), (3, true), (5, false), (6, false), (9, true), (8, true), (2, true), (1, false), (3, true), (4, false), (5, false), (6, false), (9, true)]) 7 false ptree_70 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_76 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, false), (2, true), (7, true), (8, false), (9, true), (6, false), (3, true), (0, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (8, false)]) 37
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, false), (2, true), (7, true), (8, false), (9, true), (6, false), (3, true), (0, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (8, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, false), (2, true), (7, true), (8, false), (9, true), (6, false), (3, true), (0, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (8, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, false), (2, true), (7, true), (8, false), (9, true), (6, false), (3, true), (0, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (8, false)]) 6 false ptree_76 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_82 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, true), (6, true), (0, false), (3, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (8, false)]) 37
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, true), (6, true), (0, false), (3, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (8, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, true), (6, true), (0, false), (3, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (8, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, true), (6, true), (0, false), (3, false), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (8, false)]) 6 false ptree_82 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_88 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false)]) 10
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false)]) pcut_88 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_94 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true)]) 1
      (walkP (mulMask 10 H4825 T4825) [(0, true)])
      (walkML (initML H4825) [(0, true)])
      (walkML (initML T4825) [(0, true)]) pcut_94 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR4825
