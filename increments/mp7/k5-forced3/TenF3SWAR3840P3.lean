import TenF3SWAR3840Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3840

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_3 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false), (6, true), (8, true), (9, true), (3, true), (1, true), (2, true), (6, true), (8, true), (9, true), (5, true), (4, false), (7, true), (0, false), (2, true), (6, true), (8, true), (9, true)]) 24
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false), (6, true), (8, true), (9, true), (3, true), (1, true), (2, true), (6, true), (8, true), (9, true), (5, true), (4, false), (7, true), (0, false), (2, true), (6, true), (8, true), (9, true)])
      (walkML (initML H3840) [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false), (6, true), (8, true), (9, true), (3, true), (1, true), (2, true), (6, true), (8, true), (9, true), (5, true), (4, false), (7, true), (0, false), (2, true), (6, true), (8, true), (9, true)])
      (walkML (initML T3840) [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false), (6, true), (8, true), (9, true), (3, true), (1, true), (2, true), (6, true), (8, true), (9, true), (5, true), (4, false), (7, true), (0, false), (2, true), (6, true), (8, true), (9, true)]) 3 true ptree_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_11 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true), (1, false)]) 9
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true), (1, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true), (1, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true), (1, false)]) 9 true ptree_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_19 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, false), (2, true)]) 11
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, false), (2, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, false), (2, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true), (1, false), (2, true)]) 0 false ptree_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_27 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, false), (1, true), (0, false)]) 10
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, false), (1, true), (0, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, false), (1, true), (0, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, false), (1, true), (0, false)]) 2 true ptree_27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_35 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, false)]) 8
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, false)]) pcut_35 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_43 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, false)]) 10
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, false)]) 2 false ptree_43 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_51 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, false)]) 9
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, false)]) pcut_51 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_59 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, false), (8, true)]) 15
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, false), (8, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, false), (8, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, false), (8, true)]) pcut_59 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_67 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, true), (3, false), (8, true)]) 14
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, true), (3, false), (8, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, true), (3, false), (8, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, true), (3, false), (8, true)]) 4 true ptree_67 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_75 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true), (9, true), (3, false)]) 13
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true), (9, true), (3, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true), (9, true), (3, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true), (9, true), (3, false)]) 8 false ptree_75 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_83 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false), (7, false), (5, false), (6, true), (8, true), (4, false), (3, true), (6, true), (8, true), (9, true), (5, true), (4, false), (7, true), (2, true), (6, true), (8, true), (9, true)]) 25
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false), (7, false), (5, false), (6, true), (8, true), (4, false), (3, true), (6, true), (8, true), (9, true), (5, true), (4, false), (7, true), (2, true), (6, true), (8, true), (9, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false), (7, false), (5, false), (6, true), (8, true), (4, false), (3, true), (6, true), (8, true), (9, true), (5, true), (4, false), (7, true), (2, true), (6, true), (8, true), (9, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false), (7, false), (5, false), (6, true), (8, true), (4, false), (3, true), (6, true), (8, true), (9, true), (5, true), (4, false), (7, true), (2, true), (6, true), (8, true), (9, true)]) 3 true ptree_83 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_91 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true)]) 9
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true)]) 1 false ptree_91 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_99 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true)]) 7
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true)]) pcut_99 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_107 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, false), (9, false), (1, false)]) 10
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, false), (9, false), (1, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, false), (9, false), (1, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, false), (9, false), (1, false)]) pcut_107 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_115 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, false), (2, true), (9, false), (1, true), (2, true), (0, false)]) 10
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, false), (2, true), (9, false), (1, true), (2, true), (0, false)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, false), (2, true), (9, false), (1, true), (2, true), (0, false)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, false), (2, true), (9, false), (1, true), (2, true), (0, false)]) 9 false ptree_115 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_123 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, false), (2, true), (0, false), (9, false)]) 11
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, false), (2, true), (0, false), (9, false)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, false), (2, true), (0, false), (9, false)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, false), (2, true), (0, false), (9, false)]) pcut_123 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_131 :
    checkCutNonHoles allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, false), (3, false), (4, true)]) 14
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, false), (3, false), (4, true)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, false), (3, false), (4, true)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, false), (3, false), (4, true)]) pcut_131 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_139 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, true), (9, false), (0, false)]) 9
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, true), (9, false), (0, false)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, true), (9, false), (0, false)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, true), (9, false), (0, false)]) 9 false ptree_139 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3840
