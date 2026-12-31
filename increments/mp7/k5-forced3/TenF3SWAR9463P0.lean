import TenF3SWAR9463Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9463

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_9463 faces_9463 (walkB rootBox [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true), (4, false), (8, false), (0, true), (9, true), (5, false), (3, true), (9, true), (2, false), (2, false), (2, false), (7, true)]) 28
      (walkP (mulMask 10 H9463 T9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true), (4, false), (8, false), (0, true), (9, true), (5, false), (3, true), (9, true), (2, false), (2, false), (2, false), (7, true)])
      (walkML (initML H9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true), (4, false), (8, false), (0, true), (9, true), (5, false), (3, true), (9, true), (2, false), (2, false), (2, false), (7, true)])
      (walkML (initML T9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true), (4, false), (8, false), (0, true), (9, true), (5, false), (3, true), (9, true), (2, false), (2, false), (2, false), (7, true)]) 0 true ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_2 :
    checkChild allOrds_9463 faces_9463 (walkB rootBox [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true), (4, false), (8, false), (0, true), (9, true)]) 21
      (walkP (mulMask 10 H9463 T9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true), (4, false), (8, false), (0, true), (9, true)])
      (walkML (initML H9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true), (4, false), (8, false), (0, true), (9, true)])
      (walkML (initML T9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true), (4, false), (8, false), (0, true), (9, true)]) 5 true ptree_2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_4 :
    checkCutNonHoles allOrds_9463 faces_9463 (walkB rootBox [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true), (4, true), (5, false), (0, true), (9, true), (8, false)]) 22
      (walkP (mulMask 10 H9463 T9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true), (4, true), (5, false), (0, true), (9, true), (8, false)])
      (walkML (initML H9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true), (4, true), (5, false), (0, true), (9, true), (8, false)])
      (walkML (initML T9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true), (4, true), (5, false), (0, true), (9, true), (8, false)]) pcut_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_6 :
    checkChild allOrds_9463 faces_9463 (walkB rootBox [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true)]) 13
      (walkP (mulMask 10 H9463 T9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true)])
      (walkML (initML H9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true)])
      (walkML (initML T9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true)]) 5 false ptree_6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_8 :
    checkChild allOrds_9463 faces_9463 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, false)]) 5
      (walkP (mulMask 10 H9463 T9463) [(0, true), (1, true), (6, true), (2, false), (9, false)])
      (walkML (initML H9463) [(0, true), (1, true), (6, true), (2, false), (9, false)])
      (walkML (initML T9463) [(0, true), (1, true), (6, true), (2, false), (9, false)]) 5 false ptree_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_10 :
    checkCutNonHoles allOrds_9463 faces_9463 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (7, true), (3, true), (9, true), (5, true), (8, true)]) 18
      (walkP (mulMask 10 H9463 T9463) [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (7, true), (3, true), (9, true), (5, true), (8, true)])
      (walkML (initML H9463) [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (7, true), (3, true), (9, true), (5, true), (8, true)])
      (walkML (initML T9463) [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (7, true), (3, true), (9, true), (5, true), (8, true)]) pcut_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_12 :
    checkCutNonHoles allOrds_9463 faces_9463 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true), (0, false)]) 8
      (walkP (mulMask 10 H9463 T9463) [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true), (0, false)])
      (walkML (initML H9463) [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true), (0, false)])
      (walkML (initML T9463) [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true), (0, false)]) pcut_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_14 :
    checkChild allOrds_9463 faces_9463 (walkB rootBox [(0, true), (1, true), (6, true), (2, true), (9, true), (5, false), (3, true), (4, false), (8, false), (7, false), (4, true), (0, false), (1, true), (3, true), (6, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (9, true), (4, false), (8, false), (0, false), (1, true), (2, true), (3, true), (6, true)]) 30
      (walkP (mulMask 10 H9463 T9463) [(0, true), (1, true), (6, true), (2, true), (9, true), (5, false), (3, true), (4, false), (8, false), (7, false), (4, true), (0, false), (1, true), (3, true), (6, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (9, true), (4, false), (8, false), (0, false), (1, true), (2, true), (3, true), (6, true)])
      (walkML (initML H9463) [(0, true), (1, true), (6, true), (2, true), (9, true), (5, false), (3, true), (4, false), (8, false), (7, false), (4, true), (0, false), (1, true), (3, true), (6, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (9, true), (4, false), (8, false), (0, false), (1, true), (2, true), (3, true), (6, true)])
      (walkML (initML T9463) [(0, true), (1, true), (6, true), (2, true), (9, true), (5, false), (3, true), (4, false), (8, false), (7, false), (4, true), (0, false), (1, true), (3, true), (6, true), (5, true), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false), (9, true), (4, false), (8, false), (0, false), (1, true), (2, true), (3, true), (6, true)]) 7 false ptree_14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_16 :
    checkCutNonHoles allOrds_9463 faces_9463 (walkB rootBox [(0, true), (1, true), (6, true), (2, true), (9, true), (5, false), (3, true), (4, false)]) 8
      (walkP (mulMask 10 H9463 T9463) [(0, true), (1, true), (6, true), (2, true), (9, true), (5, false), (3, true), (4, false)])
      (walkML (initML H9463) [(0, true), (1, true), (6, true), (2, true), (9, true), (5, false), (3, true), (4, false)])
      (walkML (initML T9463) [(0, true), (1, true), (6, true), (2, true), (9, true), (5, false), (3, true), (4, false)]) pcut_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_18 :
    checkCutNonHoles allOrds_9463 faces_9463 (walkB rootBox [(0, true)]) 1
      (walkP (mulMask 10 H9463 T9463) [(0, true)])
      (walkML (initML H9463) [(0, true)])
      (walkML (initML T9463) [(0, true)]) pcut_18 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9463
