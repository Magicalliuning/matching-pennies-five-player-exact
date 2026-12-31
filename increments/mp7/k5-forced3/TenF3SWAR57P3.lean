import TenF3SWAR57Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR57

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_3 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (9, true), (5, true), (7, true), (0, false), (2, true)]) 17
      (walkP (mulMask 10 H57 T57) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (9, true), (5, true), (7, true), (0, false), (2, true)])
      (walkML (initML H57) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (9, true), (5, true), (7, true), (0, false), (2, true)])
      (walkML (initML T57) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (9, true), (5, true), (7, true), (0, false), (2, true)]) pcut_3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_11 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, false), (9, true)]) 10
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, false), (9, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, false), (9, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, false), (9, true)]) 1 false ptree_11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_19 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false)]) 15
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false)]) pcut_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_27 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, true), (1, true), (2, true), (9, true)]) 10
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, true), (1, true), (2, true), (9, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, true), (1, true), (2, true), (9, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, true), (1, true), (2, true), (9, true)]) 1 false ptree_27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_35 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (7, false), (8, false), (1, true), (2, true), (1, true)]) 9
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, false), (1, true), (2, true), (1, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, false), (1, true), (2, true), (1, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, false), (1, true), (2, true), (1, true)]) 2 true ptree_35 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_43 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (7, true)]) 5
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, false), (7, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, false), (7, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, false), (7, true)]) 6 true ptree_43 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_51 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, true), (6, false), (3, true)]) 10
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, true), (6, false), (3, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, true), (6, false), (3, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, true), (6, false), (3, true)]) pcut_51 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_59 :
    checkCutNonHoles allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false)]) 9
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false)]) pcut_59 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_67 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false), (5, false), (6, false), (9, false), (0, false), (1, true), (4, false), (7, false), (8, true), (2, false), (1, true), (3, true), (8, true), (5, true), (0, false), (4, false), (6, false), (7, false)]) 32
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false), (5, false), (6, false), (9, false), (0, false), (1, true), (4, false), (7, false), (8, true), (2, false), (1, true), (3, true), (8, true), (5, true), (0, false), (4, false), (6, false), (7, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false), (5, false), (6, false), (9, false), (0, false), (1, true), (4, false), (7, false), (8, true), (2, false), (1, true), (3, true), (8, true), (5, true), (0, false), (4, false), (6, false), (7, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false), (5, false), (6, false), (9, false), (0, false), (1, true), (4, false), (7, false), (8, true), (2, false), (1, true), (3, true), (8, true), (5, true), (0, false), (4, false), (6, false), (7, false)]) 9 true ptree_67 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_75 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true)]) 10
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true)]) 8 false ptree_75 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_83 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, true), (6, true), (4, false), (9, false), (5, true), (6, true), (8, false), (3, false), (3, false), (7, true), (8, false), (8, false)]) 23
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, true), (6, true), (4, false), (9, false), (5, true), (6, true), (8, false), (3, false), (3, false), (7, true), (8, false), (8, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, true), (6, true), (4, false), (9, false), (5, true), (6, true), (8, false), (3, false), (3, false), (7, true), (8, false), (8, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, true), (6, true), (4, false), (9, false), (5, true), (6, true), (8, false), (3, false), (3, false), (7, true), (8, false), (8, false)]) 1 false ptree_83 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_91 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false), (4, false), (8, false), (9, false), (3, false), (5, true), (6, true), (8, false), (1, false), (2, true), (5, true), (6, true), (7, false), (4, true), (0, false), (3, false), (8, false)]) 32
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false), (4, false), (8, false), (9, false), (3, false), (5, true), (6, true), (8, false), (1, false), (2, true), (5, true), (6, true), (7, false), (4, true), (0, false), (3, false), (8, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false), (4, false), (8, false), (9, false), (3, false), (5, true), (6, true), (8, false), (1, false), (2, true), (5, true), (6, true), (7, false), (4, true), (0, false), (3, false), (8, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false), (4, false), (8, false), (9, false), (3, false), (5, true), (6, true), (8, false), (1, false), (2, true), (5, true), (6, true), (7, false), (4, true), (0, false), (3, false), (8, false)]) 9 true ptree_91 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_99 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, true), (5, false), (5, false), (6, false), (8, true), (4, false), (6, false), (8, true), (9, false), (3, true), (5, false), (6, false), (1, true), (3, true), (4, true), (0, false), (2, true), (5, false), (6, false), (7, false), (8, true), (9, true), (0, false), (0, false), (1, false), (4, false), (9, false), (2, true), (2, true), (2, true), (3, true), (3, true), (3, true)]) 44
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, true), (5, false), (5, false), (6, false), (8, true), (4, false), (6, false), (8, true), (9, false), (3, true), (5, false), (6, false), (1, true), (3, true), (4, true), (0, false), (2, true), (5, false), (6, false), (7, false), (8, true), (9, true), (0, false), (0, false), (1, false), (4, false), (9, false), (2, true), (2, true), (2, true), (3, true), (3, true), (3, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, true), (5, false), (5, false), (6, false), (8, true), (4, false), (6, false), (8, true), (9, false), (3, true), (5, false), (6, false), (1, true), (3, true), (4, true), (0, false), (2, true), (5, false), (6, false), (7, false), (8, true), (9, true), (0, false), (0, false), (1, false), (4, false), (9, false), (2, true), (2, true), (2, true), (3, true), (3, true), (3, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, true), (5, false), (5, false), (6, false), (8, true), (4, false), (6, false), (8, true), (9, false), (3, true), (5, false), (6, false), (1, true), (3, true), (4, true), (0, false), (2, true), (5, false), (6, false), (7, false), (8, true), (9, true), (0, false), (0, false), (1, false), (4, false), (9, false), (2, true), (2, true), (2, true), (3, true), (3, true), (3, true)]) 5 false ptree_99 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_107 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false), (1, false), (3, true)]) 11
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false), (1, false), (3, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false), (1, false), (3, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false), (1, false), (3, true)]) 7 true ptree_107 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_115 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, true), (1, true)]) 8
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, true), (1, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, true), (1, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, true), (1, true)]) 4 false ptree_115 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_123 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, false), (0, false), (1, true), (2, true), (3, true), (5, true), (6, false)]) 30
      (walkP (mulMask 10 H57 T57) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, false), (0, false), (1, true), (2, true), (3, true), (5, true), (6, false)])
      (walkML (initML H57) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, false), (0, false), (1, true), (2, true), (3, true), (5, true), (6, false)])
      (walkML (initML T57) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false), (4, false), (0, false), (1, true), (2, true), (3, true), (5, true), (6, false)]) 7 false ptree_123 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR57
