import TenF3SWAR515Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR515

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (8, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (4, true), (5, false), (0, false), (1, true), (2, true), (6, true), (8, true), (9, true), (7, false), (0, false), (0, false), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (0, false), (2, true), (4, true), (4, true), (6, true), (6, true), (6, true), (8, true), (2, true), (8, true), (8, true)]) 50
      (walkP (mulMask 10 H515 T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (8, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (4, true), (5, false), (0, false), (1, true), (2, true), (6, true), (8, true), (9, true), (7, false), (0, false), (0, false), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (0, false), (2, true), (4, true), (4, true), (6, true), (6, true), (6, true), (8, true), (2, true), (8, true), (8, true)])
      (walkML (initML H515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (8, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (4, true), (5, false), (0, false), (1, true), (2, true), (6, true), (8, true), (9, true), (7, false), (0, false), (0, false), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (0, false), (2, true), (4, true), (4, true), (6, true), (6, true), (6, true), (8, true), (2, true), (8, true), (8, true)])
      (walkML (initML T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (8, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (4, true), (5, false), (0, false), (1, true), (2, true), (6, true), (8, true), (9, true), (7, false), (0, false), (0, false), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (0, false), (2, true), (4, true), (4, true), (6, true), (6, true), (6, true), (8, true), (2, true), (8, true), (8, true)]) 9 true ptree_0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_4 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true)]) 11
      (walkP (mulMask 10 H515 T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true)])
      (walkML (initML H515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true)])
      (walkML (initML T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true)]) pcut_4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_8 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false)]) 7
      (walkP (mulMask 10 H515 T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false)])
      (walkML (initML H515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false)])
      (walkML (initML T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false)]) pcut_8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_12 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true)]) 7
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true)]) 3 false ptree_12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_16 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false), (9, false)]) 9
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false), (9, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false), (9, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false), (9, false)]) pcut_16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_20 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false), (9, true), (0, true)]) 11
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false), (9, true), (0, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false), (9, true), (0, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false), (9, true), (0, true)]) 9 true ptree_20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_24 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true)]) 7
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true)]) pcut_24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_28 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true), (4, true), (5, false), (8, true), (1, false)]) 12
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true), (4, true), (5, false), (8, true), (1, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true), (4, true), (5, false), (8, true), (1, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true), (4, true), (5, false), (8, true), (1, false)]) pcut_28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_32 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (1, false), (8, true), (9, true), (5, true), (7, true)]) 16
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (1, false), (8, true), (9, true), (5, true), (7, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (1, false), (8, true), (9, true), (5, true), (7, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (1, false), (8, true), (9, true), (5, true), (7, true)]) pcut_32 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_36 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, false), (8, true)]) 11
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, false), (8, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, false), (8, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, false), (8, true)]) 2 true ptree_36 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_40 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true), (9, false)]) 11
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true), (9, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true), (9, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true), (9, false)]) pcut_40 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_44 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false), (7, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (8, false), (1, false), (2, true), (5, true), (6, true), (4, true), (0, false), (3, false), (7, false), (8, false)]) 32
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false), (7, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (8, false), (1, false), (2, true), (5, true), (6, true), (4, true), (0, false), (3, false), (7, false), (8, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false), (7, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (8, false), (1, false), (2, true), (5, true), (6, true), (4, true), (0, false), (3, false), (7, false), (8, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false), (7, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (8, false), (1, false), (2, true), (5, true), (6, true), (4, true), (0, false), (3, false), (7, false), (8, false)]) 9 true ptree_44 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_48 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false), (7, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (8, false), (1, true)]) 24
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false), (7, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (8, false), (1, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false), (7, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (8, false), (1, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false), (7, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (8, false), (1, true)]) pcut_48 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_52 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true)]) 8
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true)]) 4 false ptree_52 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_56 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true), (4, true), (1, false), (5, false), (8, false), (3, false), (4, true), (5, false), (6, false), (0, false), (5, false), (7, true), (2, false), (6, false), (9, true), (1, true), (2, true), (0, false), (3, false), (4, true), (5, false), (6, false), (7, true), (9, true)]) 32
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true), (4, true), (1, false), (5, false), (8, false), (3, false), (4, true), (5, false), (6, false), (0, false), (5, false), (7, true), (2, false), (6, false), (9, true), (1, true), (2, true), (0, false), (3, false), (4, true), (5, false), (6, false), (7, true), (9, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true), (4, true), (1, false), (5, false), (8, false), (3, false), (4, true), (5, false), (6, false), (0, false), (5, false), (7, true), (2, false), (6, false), (9, true), (1, true), (2, true), (0, false), (3, false), (4, true), (5, false), (6, false), (7, true), (9, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true), (4, true), (1, false), (5, false), (8, false), (3, false), (4, true), (5, false), (6, false), (0, false), (5, false), (7, true), (2, false), (6, false), (9, true), (1, true), (2, true), (0, false), (3, false), (4, true), (5, false), (6, false), (7, true), (9, true)]) 8 true ptree_56 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_60 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true), (7, false), (5, true), (2, false), (1, false), (4, false), (8, false), (3, false), (0, false), (4, false), (4, false), (5, true), (6, true), (7, false), (7, false), (9, true), (1, false), (5, true), (6, true), (9, true), (2, true), (0, false), (3, false), (4, false)]) 31
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true), (7, false), (5, true), (2, false), (1, false), (4, false), (8, false), (3, false), (0, false), (4, false), (4, false), (5, true), (6, true), (7, false), (7, false), (9, true), (1, false), (5, true), (6, true), (9, true), (2, true), (0, false), (3, false), (4, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true), (7, false), (5, true), (2, false), (1, false), (4, false), (8, false), (3, false), (0, false), (4, false), (4, false), (5, true), (6, true), (7, false), (7, false), (9, true), (1, false), (5, true), (6, true), (9, true), (2, true), (0, false), (3, false), (4, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true), (7, false), (5, true), (2, false), (1, false), (4, false), (8, false), (3, false), (0, false), (4, false), (4, false), (5, true), (6, true), (7, false), (7, false), (9, true), (1, false), (5, true), (6, true), (9, true), (2, true), (0, false), (3, false), (4, false)]) 7 false ptree_60 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_64 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true)]) 8
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true)]) pcut_64 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_68 :
    checkCutNonHoles allOrds_515 faces_515 (walkB rootBox [(0, false), (1, false)]) 2
      (walkP (mulMask 10 H515 T515) [(0, false), (1, false)])
      (walkML (initML H515) [(0, false), (1, false)])
      (walkML (initML T515) [(0, false), (1, false)]) pcut_68 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR515
