import TenSWAR9673Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9673

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_3 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, false), (8, false), (4, false), (5, false), (3, true), (6, true), (7, true), (4, true), (0, true), (3, true)]) 10
      (walkP (mulMask 10 H9673 T9673) [(0, false), (8, false), (4, false), (5, false), (3, true), (6, true), (7, true), (4, true), (0, true), (3, true)])
      (walkML (initML H9673) [(0, false), (8, false), (4, false), (5, false), (3, true), (6, true), (7, true), (4, true), (0, true), (3, true)])
      (walkML (initML T9673) [(0, false), (8, false), (4, false), (5, false), (3, true), (6, true), (7, true), (4, true), (0, true), (3, true)]) pcut_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_10 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, false)]) 8
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, false)]) 9 false ptree_10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_17 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true), (4, false), (9, true), (0, false), (4, false), (8, true), (3, false), (2, false), (6, true), (9, false), (1, true), (2, false), (4, false), (5, true), (0, true), (3, true), (1, true), (2, false), (4, false), (5, true), (6, true), (7, true), (8, true)]) 31
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true), (4, false), (9, true), (0, false), (4, false), (8, true), (3, false), (2, false), (6, true), (9, false), (1, true), (2, false), (4, false), (5, true), (0, true), (3, true), (1, true), (2, false), (4, false), (5, true), (6, true), (7, true), (8, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true), (4, false), (9, true), (0, false), (4, false), (8, true), (3, false), (2, false), (6, true), (9, false), (1, true), (2, false), (4, false), (5, true), (0, true), (3, true), (1, true), (2, false), (4, false), (5, true), (6, true), (7, true), (8, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true), (4, false), (9, true), (0, false), (4, false), (8, true), (3, false), (2, false), (6, true), (9, false), (1, true), (2, false), (4, false), (5, true), (0, true), (3, true), (1, true), (2, false), (4, false), (5, true), (6, true), (7, true), (8, true)]) 9 true ptree_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_24 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, false), (4, true), (0, false), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (3, true), (6, true), (7, true), (9, true)]) 21
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, false), (4, true), (0, false), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (3, true), (6, true), (7, true), (9, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, false), (4, true), (0, false), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (3, true), (6, true), (7, true), (9, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, false), (4, true), (0, false), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (3, true), (6, true), (7, true), (9, true)]) 4 true ptree_24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_31 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false), (0, false), (1, false), (6, false), (3, true), (4, true), (9, false)]) 15
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false), (0, false), (1, false), (6, false), (3, true), (4, true), (9, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false), (0, false), (1, false), (6, false), (3, true), (4, true), (9, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false), (0, false), (1, false), (6, false), (3, true), (4, true), (9, false)]) pcut_31 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_38 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, true), (8, false), (9, false), (6, true), (0, false), (1, false), (6, false), (2, true)]) 36
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, true), (8, false), (9, false), (6, true), (0, false), (1, false), (6, false), (2, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, true), (8, false), (9, false), (6, true), (0, false), (1, false), (6, false), (2, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, true), (8, false), (9, false), (6, true), (0, false), (1, false), (6, false), (2, true)]) pcut_38 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_45 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false)]) 12
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false)]) 8 true ptree_45 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_52 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, false), (2, true), (6, false)]) 9
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, false), (2, true), (6, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, false), (2, true), (6, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, false), (2, true), (6, false)]) pcut_52 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_59 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false), (8, true), (6, true), (0, true), (7, true), (0, true), (3, true), (3, true), (1, false), (1, false), (1, false), (2, true), (2, true), (2, true), (4, true), (4, true)]) 24
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false), (8, true), (6, true), (0, true), (7, true), (0, true), (3, true), (3, true), (1, false), (1, false), (1, false), (2, true), (2, true), (2, true), (4, true), (4, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false), (8, true), (6, true), (0, true), (7, true), (0, true), (3, true), (3, true), (1, false), (1, false), (1, false), (2, true), (2, true), (2, true), (4, true), (4, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false), (8, true), (6, true), (0, true), (7, true), (0, true), (3, true), (3, true), (1, false), (1, false), (1, false), (2, true), (2, true), (2, true), (4, true), (4, true)]) 4 true ptree_59 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_66 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, false), (3, true), (4, true), (9, false), (1, false), (1, false), (1, false), (2, true), (2, true), (2, true), (4, true), (4, true), (5, false), (1, false), (5, false), (5, false), (5, false), (9, true), (0, true), (3, false), (9, false)]) 35
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, false), (3, true), (4, true), (9, false), (1, false), (1, false), (1, false), (2, true), (2, true), (2, true), (4, true), (4, true), (5, false), (1, false), (5, false), (5, false), (5, false), (9, true), (0, true), (3, false), (9, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, false), (3, true), (4, true), (9, false), (1, false), (1, false), (1, false), (2, true), (2, true), (2, true), (4, true), (4, true), (5, false), (1, false), (5, false), (5, false), (5, false), (9, true), (0, true), (3, false), (9, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, false), (3, true), (4, true), (9, false), (1, false), (1, false), (1, false), (2, true), (2, true), (2, true), (4, true), (4, true), (5, false), (1, false), (5, false), (5, false), (5, false), (9, true), (0, true), (3, false), (9, false)]) 1 false ptree_66 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_73 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true), (3, true), (1, true)]) 17
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true), (3, true), (1, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true), (3, true), (1, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true), (3, true), (1, true)]) pcut_73 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_80 :
    checkCutNonHoles allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false)]) 6
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false)]) pcut_80 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9673
