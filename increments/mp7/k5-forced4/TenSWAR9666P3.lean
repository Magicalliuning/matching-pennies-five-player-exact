import TenSWAR9666Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9666

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_3 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true)]) 9
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true)]) 3 false ptree_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_11 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true), (3, false), (6, false)]) 11
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true), (3, false), (6, false)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true), (3, false), (6, false)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true), (3, false), (6, false)]) 7 true ptree_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_19 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, false), (6, false)]) 11
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, false), (6, false)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, false), (6, false)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, false), (6, false)]) 7 false ptree_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_27 :
    checkCutNonHoles allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true)]) 10
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true)]) pcut_27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_35 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, true), (3, true), (6, true), (7, false)]) 12
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, true), (3, true), (6, true), (7, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, true), (3, true), (6, true), (7, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, true), (3, true), (6, true), (7, false)]) 1 true ptree_35 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_43 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true)]) 12
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true)]) 1 true ptree_43 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_51 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false)]) 14
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false)]) 8 false ptree_51 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_59 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, false), (2, true), (8, true), (4, true), (9, true), (5, false), (8, false), (1, false), (5, false), (2, true), (1, false), (5, false), (9, false), (1, false), (2, true), (4, true), (4, true), (5, false), (8, false)]) 31
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, false), (2, true), (8, true), (4, true), (9, true), (5, false), (8, false), (1, false), (5, false), (2, true), (1, false), (5, false), (9, false), (1, false), (2, true), (4, true), (4, true), (5, false), (8, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, false), (2, true), (8, true), (4, true), (9, true), (5, false), (8, false), (1, false), (5, false), (2, true), (1, false), (5, false), (9, false), (1, false), (2, true), (4, true), (4, true), (5, false), (8, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, false), (2, true), (8, true), (4, true), (9, true), (5, false), (8, false), (1, false), (5, false), (2, true), (1, false), (5, false), (9, false), (1, false), (2, true), (4, true), (4, true), (5, false), (8, false)]) 9 false ptree_59 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_67 :
    checkCutNonHoles allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, false)]) 11
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, false)]) pcut_67 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_75 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (1, true)]) 13
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (1, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (1, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (1, true)]) 4 false ptree_75 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_83 :
    checkCutNonHoles allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true)]) 10
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true)]) pcut_83 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_91 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true)]) 13
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true)]) 4 false ptree_91 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_99 :
    checkCutNonHoles allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, false)]) 12
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, false)]) pcut_99 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9666
