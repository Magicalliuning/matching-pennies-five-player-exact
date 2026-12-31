import TenF3SWAR250Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR250

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_2 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, false)]) 9
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, false)]) 1 true ptree_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_5 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, false), (6, false), (4, true), (5, false), (8, true), (8, false), (4, true), (3, true), (3, true), (4, true), (5, false), (5, false), (6, false), (6, false), (7, true), (0, false), (5, false)]) 29
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, false), (6, false), (4, true), (5, false), (8, true), (8, false), (4, true), (3, true), (3, true), (4, true), (5, false), (5, false), (6, false), (6, false), (7, true), (0, false), (5, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, false), (6, false), (4, true), (5, false), (8, true), (8, false), (4, true), (3, true), (3, true), (4, true), (5, false), (5, false), (6, false), (6, false), (7, true), (0, false), (5, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, false), (6, false), (4, true), (5, false), (8, true), (8, false), (4, true), (3, true), (3, true), (4, true), (5, false), (5, false), (6, false), (6, false), (7, true), (0, false), (5, false)]) 6 false ptree_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (8, false), (3, false), (4, true), (5, false), (7, true), (4, true), (3, false), (4, true), (5, false), (5, false), (6, false), (0, false), (5, false), (6, false), (6, false), (6, false), (7, true), (7, true)]) 32
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (8, false), (3, false), (4, true), (5, false), (7, true), (4, true), (3, false), (4, true), (5, false), (5, false), (6, false), (0, false), (5, false), (6, false), (6, false), (6, false), (7, true), (7, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (8, false), (3, false), (4, true), (5, false), (7, true), (4, true), (3, false), (4, true), (5, false), (5, false), (6, false), (0, false), (5, false), (6, false), (6, false), (6, false), (7, true), (7, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (8, false), (3, false), (4, true), (5, false), (7, true), (4, true), (3, false), (4, true), (5, false), (5, false), (6, false), (0, false), (5, false), (6, false), (6, false), (6, false), (7, true), (7, true)]) 8 false ptree_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_11 :
    checkCutNonHoles allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true)]) 12
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true)]) pcut_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_14 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false)]) 10
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false)]) 9 true ptree_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_17 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, false)]) 11
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, false)]) 9 false ptree_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_20 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, false)]) 11
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, false)]) 9 false ptree_20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_23 :
    checkCutNonHoles allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true)]) 10
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true)]) pcut_23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_26 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, false)]) 10
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, false)]) 1 false ptree_26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_29 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, false), (2, false)]) 11
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, false), (2, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, false), (2, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, false), (2, false)]) 9 false ptree_29 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_32 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true)]) 9
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true)]) 1 true ptree_32 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_35 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, false), (1, false)]) 8
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, false), (1, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, false), (1, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, false), (1, false)]) 2 true ptree_35 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_38 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, false)]) 9
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, false)]) 1 true ptree_38 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_41 :
    checkCutNonHoles allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, true), (1, false)]) 10
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, true), (1, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, true), (1, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, true), (1, false)]) pcut_41 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_44 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, true), (2, true)]) 9
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, true), (2, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, true), (2, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, true), (2, true)]) 9 true ptree_44 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_47 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (9, true), (1, false)]) 8
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (9, true), (1, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (9, true), (1, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (9, true), (1, false)]) 2 true ptree_47 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_50 :
    checkCutNonHoles allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false)]) 5
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false)]) pcut_50 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR250
