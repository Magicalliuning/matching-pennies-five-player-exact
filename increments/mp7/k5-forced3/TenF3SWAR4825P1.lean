import TenF3SWAR4825Common

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR4825

set_option maxRecDepth 20000

open Bundles.Masks (Idx)
open TenSWARCore (DBox rootBox mulMask)
open TenSWARML (initML)
open TenSWAR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, false), (1, false), (8, true), (4, true), (0, true)]) 5
      (walkP (mulMask 10 H4825 T4825) [(0, false), (1, false), (8, true), (4, true), (0, true)])
      (walkML (initML H4825) [(0, false), (1, false), (8, true), (4, true), (0, true)])
      (walkML (initML T4825) [(0, false), (1, false), (8, true), (4, true), (0, true)]) 4 false ptree_1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_7 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, false), (2, false), (8, false)]) 5
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, false), (2, false), (8, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, false), (2, false), (8, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, false), (2, false), (8, false)]) pcut_7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_13 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (6, false), (7, true)]) 6
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, false), (6, false), (7, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, false), (6, false), (7, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, false), (6, false), (7, true)]) pcut_13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_19 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, false), (3, true), (6, false), (7, false), (0, true), (2, true)]) 10
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, false), (3, true), (6, false), (7, false), (0, true), (2, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, false), (3, true), (6, false), (7, false), (0, true), (2, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, false), (3, true), (6, false), (7, false), (0, true), (2, true)]) 0 true ptree_19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_25 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, false), (5, true), (6, true), (0, false), (1, false), (7, false), (7, false), (8, true), (9, false), (1, false), (2, true), (5, true), (6, true), (7, false)]) 21
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, false), (5, true), (6, true), (0, false), (1, false), (7, false), (7, false), (8, true), (9, false), (1, false), (2, true), (5, true), (6, true), (7, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, false), (5, true), (6, true), (0, false), (1, false), (7, false), (7, false), (8, true), (9, false), (1, false), (2, true), (5, true), (6, true), (7, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, false), (5, true), (6, true), (0, false), (1, false), (7, false), (7, false), (8, true), (9, false), (1, false), (2, true), (5, true), (6, true), (7, false)]) 0 false ptree_25 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_31 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, true), (9, true), (6, false)]) 28
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, true), (9, true), (6, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, true), (9, true), (6, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, true), (9, true), (6, false)]) pcut_31 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_37 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, true)]) 7
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, true)]) 4 false ptree_37 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_43 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false), (5, true), (9, false), (1, false)]) 12
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false), (5, true), (9, false), (1, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false), (5, true), (9, false), (1, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false), (5, true), (9, false), (1, false)]) pcut_43 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_49 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false)]) 9
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false)]) pcut_49 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_55 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false), (9, false)]) 17
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false), (9, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false), (9, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false), (9, false)]) pcut_55 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_61 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false), (0, false), (7, false), (8, false), (3, false), (1, false), (2, true), (5, true), (7, false), (0, true)]) 22
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false), (0, false), (7, false), (8, false), (3, false), (1, false), (2, true), (5, true), (7, false), (0, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false), (0, false), (7, false), (8, false), (3, false), (1, false), (2, true), (5, true), (7, false), (0, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false), (0, false), (7, false), (8, false), (3, false), (1, false), (2, true), (5, true), (7, false), (0, true)]) pcut_61 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_67 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false), (0, false), (8, true), (6, false), (2, false), (7, false), (3, true), (3, true), (5, false), (6, false), (8, true), (9, true), (9, true), (2, true), (1, false), (4, false), (5, false)]) 31
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false), (0, false), (8, true), (6, false), (2, false), (7, false), (3, true), (3, true), (5, false), (6, false), (8, true), (9, true), (9, true), (2, true), (1, false), (4, false), (5, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false), (0, false), (8, true), (6, false), (2, false), (7, false), (3, true), (3, true), (5, false), (6, false), (8, true), (9, true), (9, true), (2, true), (1, false), (4, false), (5, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false), (0, false), (8, true), (6, false), (2, false), (7, false), (3, true), (3, true), (5, false), (6, false), (8, true), (9, true), (9, true), (2, true), (1, false), (4, false), (5, false)]) 6 false ptree_67 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_73 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false)]) 10
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false)]) 0 true ptree_73 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_79 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, false)]) 27
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, false)]) 6 false ptree_79 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_85 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true)]) 21
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true)]) pcut_85 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem non_91 :
    checkCutNonHoles allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false)]) 6
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false)]) pcut_91 = true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR4825
