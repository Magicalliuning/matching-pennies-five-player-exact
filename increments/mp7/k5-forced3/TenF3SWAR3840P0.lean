import TenF3SWAR3840Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3840

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false), (6, true), (8, true), (9, true), (3, true), (1, true), (2, true), (6, true), (8, true), (9, true), (5, true), (4, false), (7, true), (0, false), (2, true), (6, true), (8, true), (9, true), (3, false), (5, false), (0, false), (1, true), (2, true), (4, false), (6, true), (8, true), (9, true), (7, false), (0, false), (0, false), (1, true), (2, true), (2, true), (3, true), (5, true), (7, true), (0, false), (4, false), (2, true), (4, false)]) 46
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false), (6, true), (8, true), (9, true), (3, true), (1, true), (2, true), (6, true), (8, true), (9, true), (5, true), (4, false), (7, true), (0, false), (2, true), (6, true), (8, true), (9, true), (3, false), (5, false), (0, false), (1, true), (2, true), (4, false), (6, true), (8, true), (9, true), (7, false), (0, false), (0, false), (1, true), (2, true), (2, true), (3, true), (5, true), (7, true), (0, false), (4, false), (2, true), (4, false)])
      (walkML (initML H3840) [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false), (6, true), (8, true), (9, true), (3, true), (1, true), (2, true), (6, true), (8, true), (9, true), (5, true), (4, false), (7, true), (0, false), (2, true), (6, true), (8, true), (9, true), (3, false), (5, false), (0, false), (1, true), (2, true), (4, false), (6, true), (8, true), (9, true), (7, false), (0, false), (0, false), (1, true), (2, true), (2, true), (3, true), (5, true), (7, true), (0, false), (4, false), (2, true), (4, false)])
      (walkML (initML T3840) [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false), (6, true), (8, true), (9, true), (3, true), (1, true), (2, true), (6, true), (8, true), (9, true), (5, true), (4, false), (7, true), (0, false), (2, true), (6, true), (8, true), (9, true), (3, false), (5, false), (0, false), (1, true), (2, true), (4, false), (6, true), (8, true), (9, true), (7, false), (0, false), (0, false), (1, true), (2, true), (2, true), (3, true), (5, true), (7, true), (0, false), (4, false), (2, true), (4, false)]) 4 false ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, false), (1, true), (2, true), (1, true), (2, true), (0, true)]) 11
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, false), (1, true), (2, true), (1, true), (2, true), (0, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, false), (1, true), (2, true), (1, true), (2, true), (0, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, false), (1, true), (2, true), (1, true), (2, true), (0, true)]) 9 true ptree_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_16 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false), (1, true), (2, true), (0, true), (3, false)]) 13
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false), (1, true), (2, true), (0, true), (3, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false), (1, true), (2, true), (0, true), (3, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false), (1, true), (2, true), (0, true), (3, false)]) 8 false ptree_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_24 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false)]) 9
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false)]) pcut_24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_32 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, true), (1, true), (2, true)]) 10
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, true), (1, true), (2, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, true), (1, true), (2, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, true), (1, true), (2, true)]) 0 false ptree_32 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_40 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, false), (1, true), (2, true), (9, true), (3, false)]) 13
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, false), (1, true), (2, true), (9, true), (3, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, false), (1, true), (2, true), (9, true), (3, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, false), (1, true), (2, true), (9, true), (3, false)]) 4 true ptree_40 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_48 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (3, false)]) 13
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (3, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (3, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (3, false)]) 4 true ptree_48 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_56 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, false), (8, false), (6, true), (7, false), (5, true), (5, true), (8, true), (6, true), (4, false), (5, true), (6, true), (7, false), (3, true), (1, true), (2, true), (4, false), (5, true), (6, true), (7, false), (8, true), (3, false), (0, true), (3, true), (9, true), (1, true), (1, true), (2, true), (2, true), (4, false), (4, false), (4, false)]) 44
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, false), (8, false), (6, true), (7, false), (5, true), (5, true), (8, true), (6, true), (4, false), (5, true), (6, true), (7, false), (3, true), (1, true), (2, true), (4, false), (5, true), (6, true), (7, false), (8, true), (3, false), (0, true), (3, true), (9, true), (1, true), (1, true), (2, true), (2, true), (4, false), (4, false), (4, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, false), (8, false), (6, true), (7, false), (5, true), (5, true), (8, true), (6, true), (4, false), (5, true), (6, true), (7, false), (3, true), (1, true), (2, true), (4, false), (5, true), (6, true), (7, false), (8, true), (3, false), (0, true), (3, true), (9, true), (1, true), (1, true), (2, true), (2, true), (4, false), (4, false), (4, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, false), (8, false), (6, true), (7, false), (5, true), (5, true), (8, true), (6, true), (4, false), (5, true), (6, true), (7, false), (3, true), (1, true), (2, true), (4, false), (5, true), (6, true), (7, false), (8, true), (3, false), (0, true), (3, true), (9, true), (1, true), (1, true), (2, true), (2, true), (4, false), (4, false), (4, false)]) 5 true ptree_56 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_64 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, true), (3, false), (8, false), (6, false), (4, true), (5, false), (4, true), (7, true), (8, true), (7, true), (5, false), (4, true), (6, false), (3, true), (1, true), (2, true), (4, true), (5, false), (6, false), (7, true)]) 31
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, true), (3, false), (8, false), (6, false), (4, true), (5, false), (4, true), (7, true), (8, true), (7, true), (5, false), (4, true), (6, false), (3, true), (1, true), (2, true), (4, true), (5, false), (6, false), (7, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, true), (3, false), (8, false), (6, false), (4, true), (5, false), (4, true), (7, true), (8, true), (7, true), (5, false), (4, true), (6, false), (3, true), (1, true), (2, true), (4, true), (5, false), (6, false), (7, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, true), (3, false), (8, false), (6, false), (4, true), (5, false), (4, true), (7, true), (8, true), (7, true), (5, false), (4, true), (6, false), (3, true), (1, true), (2, true), (4, true), (5, false), (6, false), (7, true)]) 7 true ptree_64 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_72 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true), (9, false), (3, false), (4, true), (5, false), (8, false), (6, false), (4, true), (7, true), (8, true), (7, true), (6, false), (4, true), (5, false), (3, true), (1, true), (2, true), (4, true), (5, false), (6, false), (7, true)]) 31
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true), (9, false), (3, false), (4, true), (5, false), (8, false), (6, false), (4, true), (7, true), (8, true), (7, true), (6, false), (4, true), (5, false), (3, true), (1, true), (2, true), (4, true), (5, false), (6, false), (7, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true), (9, false), (3, false), (4, true), (5, false), (8, false), (6, false), (4, true), (7, true), (8, true), (7, true), (6, false), (4, true), (5, false), (3, true), (1, true), (2, true), (4, true), (5, false), (6, false), (7, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true), (9, false), (3, false), (4, true), (5, false), (8, false), (6, false), (4, true), (7, true), (8, true), (7, true), (6, false), (4, true), (5, false), (3, true), (1, true), (2, true), (4, true), (5, false), (6, false), (7, true)]) 7 true ptree_72 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_80 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false)]) 6
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false)]) pcut_80 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_88 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (1, false)]) 10
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (1, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (1, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (1, false)]) 2 true ptree_88 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_96 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, false), (1, true), (2, true), (9, false)]) 12
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, false), (1, true), (2, true), (9, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, false), (1, true), (2, true), (9, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, false), (1, true), (2, true), (9, false)]) 3 false ptree_96 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_104 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (1, false)]) 6
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, false)]) 2 false ptree_104 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_112 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true)]) 4
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true)]) pcut_112 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_120 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, false), (2, false)]) 9
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, false), (2, false)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, false), (2, false)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, false), (2, false)]) 0 true ptree_120 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_128 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false), (5, false), (8, false), (3, false), (6, false), (7, false), (4, true), (5, true), (3, false), (6, false), (7, false), (9, false), (8, true), (0, false), (1, true), (1, true), (2, true), (2, true), (3, false), (3, false), (3, false), (4, false), (5, false), (8, false), (1, true), (2, true), (6, false), (6, false), (6, false), (7, false), (7, false), (7, false), (9, false)]) 51
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false), (5, false), (8, false), (3, false), (6, false), (7, false), (4, true), (5, true), (3, false), (6, false), (7, false), (9, false), (8, true), (0, false), (1, true), (1, true), (2, true), (2, true), (3, false), (3, false), (3, false), (4, false), (5, false), (8, false), (1, true), (2, true), (6, false), (6, false), (6, false), (7, false), (7, false), (7, false), (9, false)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false), (5, false), (8, false), (3, false), (6, false), (7, false), (4, true), (5, true), (3, false), (6, false), (7, false), (9, false), (8, true), (0, false), (1, true), (1, true), (2, true), (2, true), (3, false), (3, false), (3, false), (4, false), (5, false), (8, false), (1, true), (2, true), (6, false), (6, false), (6, false), (7, false), (7, false), (7, false), (9, false)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false), (5, false), (8, false), (3, false), (6, false), (7, false), (4, true), (5, true), (3, false), (6, false), (7, false), (9, false), (8, true), (0, false), (1, true), (1, true), (2, true), (2, true), (3, false), (3, false), (3, false), (4, false), (5, false), (8, false), (1, true), (2, true), (6, false), (6, false), (6, false), (7, false), (7, false), (7, false), (9, false)]) 9 false ptree_128 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_136 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, true)]) 10
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, true)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, true)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, true)]) 9 true ptree_136 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3840
