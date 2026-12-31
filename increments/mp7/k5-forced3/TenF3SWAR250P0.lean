import TenF3SWAR250Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR250

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, false), (8, false), (3, false), (5, true)]) 5
      (walkP (mulMask 10 H250 T250) [(0, false), (1, false), (8, false), (3, false), (5, true)])
      (walkML (initML H250) [(0, false), (1, false), (8, false), (3, false), (5, true)])
      (walkML (initML T250) [(0, false), (1, false), (8, false), (3, false), (5, true)]) 7 false ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_3 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, true), (9, true)]) 12
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, true), (9, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, true), (9, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, true), (9, true)]) 3 false ptree_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_6 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, true), (4, false), (8, true), (8, false), (0, false), (3, true), (3, true), (4, false), (4, false)]) 24
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, true), (4, false), (8, true), (8, false), (0, false), (3, true), (3, true), (4, false), (4, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, true), (4, false), (8, true), (8, false), (0, false), (3, true), (3, true), (4, false), (4, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, true), (4, false), (8, true), (8, false), (0, false), (3, true), (3, true), (4, false), (4, false)]) 4 false ptree_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_9 :
    checkCutNonHoles allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (8, false), (3, false), (4, true)]) 17
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (8, false), (3, false), (4, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (8, false), (3, false), (4, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (8, false), (3, false), (4, true)]) pcut_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_12 :
    checkCutNonHoles allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false)]) 10
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false)]) pcut_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_15 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true)]) 10
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true)]) 9 true ptree_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_18 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true)]) 11
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true)]) 9 true ptree_18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_21 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, true)]) 11
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, true)]) 9 false ptree_21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_24 :
    checkCutNonHoles allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false)]) 9
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false)]) pcut_24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_27 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, true), (1, false)]) 11
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, true), (1, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, true), (1, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, true), (1, false)]) 2 false ptree_27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_30 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, false), (2, true)]) 11
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, false), (2, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, false), (2, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, false), (2, true)]) 9 false ptree_30 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_33 :
    checkCutNonHoles allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true)]) 7
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true)]) pcut_33 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_36 :
    checkCutNonHoles allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, false), (1, false)]) 8
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, false), (1, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, false), (1, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, false), (1, false)]) pcut_36 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_39 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, true), (1, false), (9, true)]) 11
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, true), (1, false), (9, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, true), (1, false), (9, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, true), (1, false), (9, true)]) 2 true ptree_39 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_42 :
    checkCutNonHoles allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, true)]) 9
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, true)]) pcut_42 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_45 :
    checkCutNonHoles allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true)]) 7
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true)]) pcut_45 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_48 :
    checkCutNonHoles allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (9, true)]) 7
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (9, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (9, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (9, true)]) pcut_48 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_51 :
    checkCutNonHoles allOrds_250 faces_250 (walkB rootBox [(0, false), (1, false)]) 2
      (walkP (mulMask 10 H250 T250) [(0, false), (1, false)])
      (walkML (initML H250) [(0, false), (1, false)])
      (walkML (initML T250) [(0, false), (1, false)]) pcut_51 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR250
