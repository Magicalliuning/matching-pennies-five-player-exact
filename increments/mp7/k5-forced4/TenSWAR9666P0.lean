import TenSWAR9666Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9666

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, false), (0, true)]) 3
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, false), (0, true)])
      (walkML (initML H9666) [(0, false), (0, false), (0, true)])
      (walkML (initML T9666) [(0, false), (0, false), (0, true)]) 3 true ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_8 :
    checkCutNonHoles allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, false), (3, true)]) 7
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, false), (3, true)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, false), (3, true)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, false), (3, true)]) pcut_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_16 :
    checkCutNonHoles allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true), (3, true)]) 10
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true), (3, true)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true), (3, true)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true), (3, true)]) pcut_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_24 :
    checkCutNonHoles allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false), (4, true)]) 17
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false), (4, true)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false), (4, true)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false), (4, true)]) pcut_24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_32 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, false), (3, false), (6, true)]) 11
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, false), (3, false), (6, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, false), (3, false), (6, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, false), (3, false), (6, true)]) 7 true ptree_32 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_40 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true)]) 12
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true)]) 1 true ptree_40 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_48 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, false), (2, true), (8, true), (4, true), (9, true), (5, false), (8, false), (1, false), (5, false), (2, true), (1, false), (5, false), (9, false), (1, false), (2, true), (4, true), (4, true), (5, false), (8, false), (9, true), (0, true), (3, false), (9, false)]) 35
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, false), (2, true), (8, true), (4, true), (9, true), (5, false), (8, false), (1, false), (5, false), (2, true), (1, false), (5, false), (9, false), (1, false), (2, true), (4, true), (4, true), (5, false), (8, false), (9, true), (0, true), (3, false), (9, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, false), (2, true), (8, true), (4, true), (9, true), (5, false), (8, false), (1, false), (5, false), (2, true), (1, false), (5, false), (9, false), (1, false), (2, true), (4, true), (4, true), (5, false), (8, false), (9, true), (0, true), (3, false), (9, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, false), (2, true), (8, true), (4, true), (9, true), (5, false), (8, false), (1, false), (5, false), (2, true), (1, false), (5, false), (9, false), (1, false), (2, true), (4, true), (4, true), (5, false), (8, false), (9, true), (0, true), (3, false), (9, false)]) 1 false ptree_48 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_56 :
    checkCutNonHoles allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, false), (7, false)]) 12
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, false), (7, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, false), (7, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, false), (7, false)]) pcut_56 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_64 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, true), (5, true), (9, true), (2, false), (8, false), (2, false), (4, false), (1, true), (2, false), (4, false), (9, false), (1, true), (2, false), (4, false), (5, true), (5, true), (8, false)]) 31
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, true), (5, true), (9, true), (2, false), (8, false), (2, false), (4, false), (1, true), (2, false), (4, false), (9, false), (1, true), (2, false), (4, false), (5, true), (5, true), (8, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, true), (5, true), (9, true), (2, false), (8, false), (2, false), (4, false), (1, true), (2, false), (4, false), (9, false), (1, true), (2, false), (4, false), (5, true), (5, true), (8, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, true), (5, true), (9, true), (2, false), (8, false), (2, false), (4, false), (1, true), (2, false), (4, false), (9, false), (1, true), (2, false), (4, false), (5, true), (5, true), (8, false)]) 9 false ptree_64 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_72 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true)]) 12
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true)]) 1 false ptree_72 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_80 :
    checkCutNonHoles allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false)]) 16
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false)]) pcut_80 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_88 :
    checkCutNonHoles allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true), (3, false), (6, false), (7, true)]) 12
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true), (3, false), (6, false), (7, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true), (3, false), (6, false), (7, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true), (3, false), (6, false), (7, true)]) pcut_88 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_96 :
    checkCutNonHoles allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, false), (1, true)]) 13
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, false), (1, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, false), (1, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, false), (1, true)]) pcut_96 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_104 :
    checkCutNonHoles allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, true)]) 5
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, true)]) pcut_104 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9666
