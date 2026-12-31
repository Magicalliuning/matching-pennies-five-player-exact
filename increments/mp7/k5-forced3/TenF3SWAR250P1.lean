import TenF3SWAR250Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR250

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, false), (1, false)]) 10
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, false), (1, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, false), (1, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, false), (1, false)]) 2 true ptree_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_4 :
    checkCutNonHoles allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, true)]) 11
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, true)]) pcut_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (8, false), (3, false), (4, false), (5, true), (6, true), (5, true), (3, false), (4, false), (4, false), (5, true), (6, true), (6, true), (7, false), (0, false), (4, false), (7, false), (7, false), (7, false)]) 32
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (8, false), (3, false), (4, false), (5, true), (6, true), (5, true), (3, false), (4, false), (4, false), (5, true), (6, true), (6, true), (7, false), (0, false), (4, false), (7, false), (7, false), (7, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (8, false), (3, false), (4, false), (5, true), (6, true), (5, true), (3, false), (4, false), (4, false), (5, true), (6, true), (6, true), (7, false), (0, false), (4, false), (7, false), (7, false), (7, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (8, false), (3, false), (4, false), (5, true), (6, true), (5, true), (3, false), (4, false), (4, false), (5, true), (6, true), (6, true), (7, false), (0, false), (4, false), (7, false), (7, false), (7, false)]) 8 false ptree_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_10 :
    checkCutNonHoles allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true)]) 13
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true)]) pcut_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_13 :
    checkCutNonHoles allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true)]) 9
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true)]) pcut_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_16 :
    checkCutNonHoles allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true)]) 10
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true)]) pcut_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_19 :
    checkCutNonHoles allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true)]) 11
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true)]) pcut_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_22 :
    checkCutNonHoles allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, true)]) 11
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, true)]) pcut_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_25 :
    checkCutNonHoles allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true)]) 8
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true)]) pcut_25 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_28 :
    checkCutNonHoles allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, true)]) 10
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, true)]) pcut_28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_31 :
    checkCutNonHoles allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, false), (2, false)]) 11
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, false), (2, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, false), (2, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, false), (2, false)]) pcut_31 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_34 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, false), (1, false), (2, false), (1, false)]) 10
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, false), (1, false), (2, false), (1, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, false), (1, false), (2, false), (1, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, false), (1, false), (2, false), (1, false)]) 2 true ptree_34 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_37 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, false), (1, false)]) 10
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, false), (1, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, false), (1, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, false), (1, false)]) 2 true ptree_37 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_40 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, true), (1, true)]) 10
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, true), (1, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, true), (1, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, true), (1, true)]) 2 true ptree_40 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_43 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, true), (2, true), (9, false)]) 10
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, true), (2, true), (9, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, true), (2, true), (9, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, true), (2, true), (9, false)]) 1 false ptree_43 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_46 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (9, true), (1, false), (2, false)]) 9
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (9, true), (1, false), (2, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (9, true), (1, false), (2, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (9, true), (1, false), (2, false)]) 1 false ptree_46 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_49 :
    checkCutNonHoles allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false)]) 6
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false)]) pcut_49 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_52 :
    checkCutNonHoles allOrds_250 faces_250 rootBox 0 (mulMask 10 H250 T250) (initML H250) (initML T250) pcut_52 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR250
