import TenF3SWAR3890Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3890

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true)]) 6
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true)])
      (walkML (initML H3890) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true)])
      (walkML (initML T3890) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true)]) 1 true ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_2 :
    checkCutNonHoles allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, false), (3, true)]) 3
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, false), (3, true)])
      (walkML (initML H3890) [(0, true), (1, false), (3, true)])
      (walkML (initML T3890) [(0, true), (1, false), (3, true)]) pcut_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_4 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, false)]) 3
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, false)])
      (walkML (initML H3890) [(0, true), (1, true), (3, false)])
      (walkML (initML T3890) [(0, true), (1, true), (3, false)]) 2 false ptree_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_6 :
    checkCutNonHoles allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, false), (9, false), (7, false), (6, false)]) 7
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, false), (9, false), (7, false), (6, false)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, false), (9, false), (7, false), (6, false)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, false), (9, false), (7, false), (6, false)]) pcut_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_8 :
    checkCutNonHoles allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, false), (9, false)]) 5
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, false), (9, false)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, false), (9, false)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, false), (9, false)]) pcut_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false), (2, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true)]) 23
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false), (2, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false), (2, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false), (2, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true)]) 1 false ptree_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_12 :
    checkCutNonHoles allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false)]) 16
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false), (6, false)]) pcut_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_14 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true)]) 7
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true)]) 1 true ptree_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_16 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (7, false), (9, false), (0, false), (5, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, false), (2, true), (3, true), (4, true), (5, false), (1, true), (7, false)]) 28
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (7, false), (9, false), (0, false), (5, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, false), (2, true), (3, true), (4, true), (5, false), (1, true), (7, false)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (7, false), (9, false), (0, false), (5, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, false), (2, true), (3, true), (4, true), (5, false), (1, true), (7, false)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (7, false), (9, false), (0, false), (5, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, false), (2, true), (3, true), (4, true), (5, false), (1, true), (7, false)]) 8 false ptree_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_18 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (7, false), (9, false), (0, false), (5, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, false), (8, false), (9, false), (6, true), (0, false), (1, false), (6, false), (2, true), (2, true), (3, true), (3, true), (4, true), (4, true), (5, false), (7, false), (8, false), (2, true), (3, true), (4, true), (7, false)]) 47
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (7, false), (9, false), (0, false), (5, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, false), (8, false), (9, false), (6, true), (0, false), (1, false), (6, false), (2, true), (2, true), (3, true), (3, true), (4, true), (4, true), (5, false), (7, false), (8, false), (2, true), (3, true), (4, true), (7, false)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (7, false), (9, false), (0, false), (5, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, false), (8, false), (9, false), (6, true), (0, false), (1, false), (6, false), (2, true), (2, true), (3, true), (3, true), (4, true), (4, true), (5, false), (7, false), (8, false), (2, true), (3, true), (4, true), (7, false)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (7, false), (9, false), (0, false), (5, false), (9, false), (1, false), (3, true), (4, true), (7, false), (8, false), (9, false), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, false), (8, false), (9, false), (6, true), (0, false), (1, false), (6, false), (2, true), (2, true), (3, true), (3, true), (4, true), (4, true), (5, false), (7, false), (8, false), (2, true), (3, true), (4, true), (7, false)]) 8 false ptree_18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_20 :
    checkCutNonHoles allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (7, false), (9, false), (0, false), (5, false), (9, false), (1, false), (3, true), (4, true)]) 18
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (7, false), (9, false), (0, false), (5, false), (9, false), (1, false), (3, true), (4, true)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (7, false), (9, false), (0, false), (5, false), (9, false), (1, false), (3, true), (4, true)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (7, false), (9, false), (0, false), (5, false), (9, false), (1, false), (3, true), (4, true)]) pcut_20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_22 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true)]) 7
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true)]) 6 false ptree_22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_24 :
    checkCutNonHoles allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, true)]) 4
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, true)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, true)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, true)]) pcut_24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_26 :
    checkCutNonHoles allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true)]) 2
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true)])
      (walkML (initML H3890) [(0, true), (1, true)])
      (walkML (initML T3890) [(0, true), (1, true)]) pcut_26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_28 :
    checkCutNonHoles allOrds_3890 faces_3890 rootBox 0 (mulMask 10 H3890 T3890) (initML H3890) (initML T3890) pcut_28 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3890
