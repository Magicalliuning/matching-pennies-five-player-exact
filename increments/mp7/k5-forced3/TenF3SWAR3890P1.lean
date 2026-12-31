import TenF3SWAR3890Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3890

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, false), (3, true), (7, false)]) 4
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, false), (3, true), (7, false)])
      (walkML (initML H3890) [(0, true), (1, false), (3, true), (7, false)])
      (walkML (initML T3890) [(0, true), (1, false), (3, true), (7, false)]) 6 true ptree_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_3 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, false), (2, true), (3, true)]) 5
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, false), (2, true), (3, true)])
      (walkML (initML H3890) [(0, true), (1, true), (3, false), (2, true), (3, true)])
      (walkML (initML T3890) [(0, true), (1, true), (3, false), (2, true), (3, true)]) 3 true ptree_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_5 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, false), (9, false), (7, false), (6, false), (0, true), (1, true), (3, true)]) 10
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, false), (9, false), (7, false), (6, false), (0, true), (1, true), (3, true)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, false), (9, false), (7, false), (6, false), (0, true), (1, true), (3, true)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, false), (9, false), (7, false), (6, false), (0, true), (1, true), (3, true)]) 0 true ptree_5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, false), (9, true), (8, true), (4, true), (7, true), (5, false)]) 9
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, false), (9, true), (8, true), (4, true), (7, true), (5, false)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, false), (9, true), (8, true), (4, true), (7, true), (5, false)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, false), (9, true), (8, true), (4, true), (7, true), (5, false)]) 7 false ptree_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_9 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false), (2, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, true), (2, true), (3, true), (5, true), (7, false), (8, false), (9, false)]) 30
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false), (2, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, true), (2, true), (3, true), (5, true), (7, false), (8, false), (9, false)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false), (2, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, true), (2, true), (3, true), (5, true), (7, false), (8, false), (9, false)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false), (2, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, true), (2, true), (3, true), (5, true), (7, false), (8, false), (9, false)]) 6 true ptree_9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_11 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false), (2, true), (4, true), (7, false), (8, false), (9, false)]) 21
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false), (2, true), (4, true), (7, false), (8, false), (9, false)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false), (2, true), (4, true), (7, false), (8, false), (9, false)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false), (2, true), (4, true), (7, false), (8, false), (9, false)]) 0 false ptree_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_13 :
    checkCutNonHoles allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true)]) 9
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true)]) pcut_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_15 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, false)]) 9
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, false)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, false)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, false)]) 6 false ptree_15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_17 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (7, false), (9, false), (0, false), (5, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, false), (2, true), (3, true), (5, false), (7, false)]) 28
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (7, false), (9, false), (0, false), (5, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, false), (2, true), (3, true), (5, false), (7, false)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (7, false), (9, false), (0, false), (5, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, false), (2, true), (3, true), (5, false), (7, false)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (7, false), (9, false), (0, false), (5, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, false), (2, true), (3, true), (5, false), (7, false)]) 8 false ptree_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_19 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (7, false), (9, false), (0, false), (5, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, false), (8, false), (9, false)]) 30
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (7, false), (9, false), (0, false), (5, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, false), (8, false), (9, false)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (7, false), (9, false), (0, false), (5, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, false), (8, false), (9, false)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (7, false), (9, false), (0, false), (5, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, false), (8, false), (9, false)]) 6 false ptree_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_21 :
    checkCutNonHoles allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false)]) 10
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false)]) pcut_21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_23 :
    checkCutNonHoles allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true)]) 6
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true)]) pcut_23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_25 :
    checkCutNonHoles allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true)]) 3
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true)]) pcut_25 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_27 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox []) 0
      (walkP (mulMask 10 H3890 T3890) [])
      (walkML (initML H3890) [])
      (walkML (initML T3890) []) 0 false ptree_27 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3890
