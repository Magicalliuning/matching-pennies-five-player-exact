import TenSWAR9667Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9667

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, false), (2, false), (1, false), (8, true), (9, true), (3, true)]) 7
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, false), (2, false), (1, false), (8, true), (9, true), (3, true)])
      (walkML (initML H9667) [(0, true), (3, false), (2, false), (1, false), (8, true), (9, true), (3, true)])
      (walkML (initML T9667) [(0, true), (3, false), (2, false), (1, false), (8, true), (9, true), (3, true)]) 6 true ptree_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_17 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, false), (0, true)]) 10
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, false), (0, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, false), (0, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, false), (0, true)]) pcut_17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_27 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (7, true)]) 5
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, false), (7, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, false), (7, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, false), (7, true)]) 0 false ptree_27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_37 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false), (5, true)]) 10
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false), (5, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false), (5, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false), (5, true)]) 3 true ptree_37 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_47 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true), (3, false), (4, false), (9, false), (1, true), (2, false), (4, false), (5, true), (6, true), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, true), (8, true)]) 31
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true), (3, false), (4, false), (9, false), (1, true), (2, false), (4, false), (5, true), (6, true), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, true), (8, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true), (3, false), (4, false), (9, false), (1, true), (2, false), (4, false), (5, true), (6, true), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, true), (8, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true), (3, false), (4, false), (9, false), (1, true), (2, false), (4, false), (5, true), (6, true), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, true), (8, true)]) 9 true ptree_47 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_57 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, true)]) 9
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, true)]) pcut_57 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_67 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false)]) 18
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false)]) pcut_67 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_77 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, true)]) 16
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, true)]) 6 true ptree_77 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_87 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false), (6, false), (0, true), (1, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, true), (1, false), (2, false), (5, false), (7, true), (8, true), (9, true), (4, true), (0, true), (0, true), (1, false), (1, false), (2, false), (3, false), (4, false)]) 39
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false), (6, false), (0, true), (1, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, true), (1, false), (2, false), (5, false), (7, true), (8, true), (9, true), (4, true), (0, true), (0, true), (1, false), (1, false), (2, false), (3, false), (4, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false), (6, false), (0, true), (1, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, true), (1, false), (2, false), (5, false), (7, true), (8, true), (9, true), (4, true), (0, true), (0, true), (1, false), (1, false), (2, false), (3, false), (4, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false), (6, false), (0, true), (1, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, true), (1, false), (2, false), (5, false), (7, true), (8, true), (9, true), (4, true), (0, true), (0, true), (1, false), (1, false), (2, false), (3, false), (4, false)]) 6 false ptree_87 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_97 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true), (7, true), (4, true)]) 12
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true), (7, true), (4, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true), (7, true), (4, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true), (7, true), (4, true)]) 0 true ptree_97 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_107 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, true), (9, true), (1, false), (1, false), (5, false), (5, false), (8, true), (4, false), (5, false), (8, true)]) 21
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, true), (9, true), (1, false), (1, false), (5, false), (5, false), (8, true), (4, false), (5, false), (8, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, true), (9, true), (1, false), (1, false), (5, false), (5, false), (8, true), (4, false), (5, false), (8, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, true), (9, true), (1, false), (1, false), (5, false), (5, false), (8, true), (4, false), (5, false), (8, true)]) pcut_107 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_117 :
    checkCutNonHoles allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, false), (4, false), (1, true)]) 13
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, false), (4, false), (1, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, false), (4, false), (1, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, false), (4, false), (1, true)]) pcut_117 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_127 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, true), (7, false)]) 9
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, true), (7, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, true), (7, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, true), (7, false)]) 0 true ptree_127 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9667
