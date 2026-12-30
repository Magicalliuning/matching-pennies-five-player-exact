import ElevenFreeBook

/-! Complete combinatorial certificates for canonical 11-edge no-leaf graph `G21`:
    9 canonical codes, 175 tables (wire=154, d1=19, mord=0, cyc=0, analytic=2). -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenCertsG21
open ElevenMask ElevenFreeBook

set_option exponentiation.threshold 1100

def gIdx : Fin 22 := 21

def auts : List (Fin 7 → Fin 7) := [
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 2, 1, 4, 3, 5, 6]
]

lemma auts_ok : auts.all (isAut gIdx) = true := by decide

private def fg : FastGraph :=
  {
    inc0 := [0,1]
    inc1 := [2,3]
    inc2 := [4,5]
    inc3 := [4,6,7]
    inc4 := [2,8,9]
    inc5 := [0,6,8,10]
    inc6 := [1,3,5,7,9,10]
    tipsAt := fun e => match e.val with
      | 7 => [(4,5,7)]
      | 9 => [(2,3,9)]
      | 10 => [(0,1,10)]
      | _ => []
    sqsAt := fun e => match e.val with
      | 7 => [(0,1,6,7), (0,6,1,7)]
      | 9 => [(0,1,8,9), (6,7,8,9), (0,8,1,9), (6,8,7,9)]
      | 10 => [(2,3,8,10), (4,5,6,10), (4,6,5,10), (2,8,3,10)]
      | _ => []
    vertsAt := fun e => match e.val with
      | 2 => [[0,1]]
      | 3 => [[2,3]]
      | 5 => [[4,5]]
      | 7 => [[4,6,7]]
      | 9 => [[2,8,9]]
      | 10 => [[0,6,8,10], [1,3,5,7,9,10]]
      | _ => []
  }

private lemma fg_ok : fastGraphOK gIdx fg = true := by decide

private def autEps : List AutEdgeTuple := [
  ⟨0,1,2,3,4,5,6,7,8,9,10⟩,
  ⟨0,1,4,5,2,3,8,9,6,7,10⟩
]

private lemma autEps_ok : autEpsOK gIdx auts autEps = true := by decide

private def chunk_0 : List CodeCertEntry := [
  { code := 364, wires := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,228076755207202418197411,228076755207202418197411,0,0,0,228076755207202418197411,228076755207202418197411], extras := [(.proof 6 8 (.merge 7 8 (.wire 3 12 48 65 68 144 170) (.wire 3 12 48 65 80 260 810) (.wire 16 16 3 12 65 68 810) (.wire 3 12 48 65 68 144 682) (.wire 4 4 3 48 65 80 682))), (.proof 6 8 (.merge 7 8 (.wire 3 12 48 65 68 144 170) (.wire 3 12 48 65 80 260 810) (.wire 16 16 3 12 65 68 42) (.wire 3 12 48 65 68 144 170) (.wire 4 4 3 48 65 80 682))), (.proof 6 8 (.merge 7 8 (.wire 3 12 48 65 68 144 170) (.wire 3 12 48 65 80 260 298) (.wire 16 16 3 12 65 68 810) (.wire 3 12 48 65 68 144 682) (.wire 4 4 3 48 65 80 42))), (.analytic 10), (.analytic 11), (.proof 6 8 (.merge 7 8 (.wire 3 12 48 65 68 144 170) (.wire 3 12 48 65 80 260 810) (.wire 16 16 3 12 65 68 810) (.wire 3 12 48 65 68 144 682) (.wire 4 4 3 48 65 80 682))), (.proof 6 8 (.merge 7 8 (.wire 3 12 48 65 68 144 170) (.wire 3 12 48 65 80 260 810) (.wire 16 16 3 12 65 68 42) (.wire 3 12 48 65 68 144 170) (.wire 4 4 3 48 65 80 682))), (.proof 6 8 (.merge 7 8 (.wire 3 12 48 65 68 144 170) (.wire 3 12 48 65 80 260 298) (.wire 16 16 3 12 65 68 810) (.wire 3 12 48 65 68 144 682) (.wire 4 4 3 48 65 80 42))), (.proof 5 10 (.merge 4 7 (.wire 16 16 3 12 42 772 353) (.wire 0 0 0 0 0 0 0) (.wire 32 32 3 3 12 12 192) (.wire 3 12 48 65 80 42 772) (.wire 16 16 3 12 42 772 353))), (.proof 5 10 (.merge 4 7 (.wire 16 16 3 12 42 772 353) (.wire 0 0 0 0 0 0 0) (.wire 32 32 3 3 12 12 192) (.wire 3 12 48 65 80 42 772) (.wire 16 16 3 12 42 772 353))), (.proof 6 8 (.merge 7 8 (.wire 3 12 48 65 68 144 170) (.wire 3 12 48 65 80 260 810) (.wire 16 16 3 12 65 68 810) (.wire 3 12 48 65 68 144 682) (.wire 4 4 3 48 65 80 682))), (.proof 6 8 (.merge 7 8 (.wire 3 12 48 65 68 144 170) (.wire 3 12 48 65 80 260 810) (.wire 16 16 3 12 65 68 42) (.wire 3 12 48 65 68 144 170) (.wire 4 4 3 48 65 80 682))), (.proof 6 8 (.merge 7 8 (.wire 3 12 48 65 68 144 170) (.wire 3 12 48 65 80 260 298) (.wire 16 16 3 12 65 68 810) (.wire 3 12 48 65 68 144 682) (.wire 4 4 3 48 65 80 42))), (.proof 3 10 (.merge 2 9 (.wire 4 4 3 48 42 208 329) (.wire 0 0 0 0 0 0 0) (.wire 8 8 3 3 48 48 768) (.wire 3 12 48 257 260 42 208) (.wire 4 4 3 48 42 208 329))), (.proof 3 10 (.merge 2 9 (.wire 4 4 3 48 42 208 329) (.wire 0 0 0 0 0 0 0) (.wire 8 8 3 3 48 48 768) (.wire 3 12 48 257 260 42 208) (.wire 4 4 3 48 42 208 329))), (.proof 3 7 (.merge 6 9 (.wire 3 24 48 65 388 388 106) (.wire 3 24 48 513 388 388 554) (.wire 16 16 3 12 641 388 810) (.wire 3 12 48 80 132 193 298) (.wire 1 1 24 48 42 388 388))), (.proof 1 7 (.merge 0 9 (.wire 1 1 12 18 48 42 388) (.wire 0 0 0 0 0 0 0) (.wire 2 2 12 12 48 48 704) (.wire 3 12 48 80 132 42 193) (.wire 1 1 12 18 48 42 388))), (.proof 1 9 (.merge 0 9 (.wire 1 1 6 12 48 42 208) (.wire 0 0 0 0 0 0 0) (.wire 2 2 12 12 48 48 832) (.wire 3 12 48 80 260 42 321) (.wire 1 1 6 12 48 42 208))), (.proof 3 10 (.merge 6 7 (.wire 3 9 48 80 772 772 106) (.wire 3 9 48 144 772 772 170) (.wire 1 1 16 16 12 772 682) (.wire 3 12 48 65 80 516 554) (.wire 16 16 3 9 42 772 772))), (.proof 3 10 (.merge 6 7 (.wire 3 9 48 80 772 772 106) (.wire 3 9 48 144 772 772 170) (.wire 1 1 16 16 12 772 682) (.wire 3 12 48 65 80 516 554) (.wire 16 16 3 9 42 772 772))), (.proof 3 10 (.merge 6 7 (.wire 3 9 48 80 772 772 106) (.wire 3 9 48 144 772 772 170) (.wire 1 1 16 16 12 772 682) (.wire 3 12 48 65 80 516 554) (.wire 16 16 3 9 42 772 772)))] },
  { code := 368, wires := [258071125606846685249888,258071125606846685249888,276924309976777215967616,295370477589734464684963,295370477589734464684963,114629234117336202216307,295370477589734464684963,227914148238497158005667,114629234117336202216307,258071125606846685249888,258071125606846685249888,208245883832855677633393,208245883832855677633393,208245883832855677633393,208245883832855677633393,68696886411991494427555,208245883832855677633393,147685238794867232211216,276924309976777215967616,208093121723599663137393,276924309976777215967616,246080155928033967997841,246080155928033967997841,114629234117336202216307,246080155928033967997841,246080155928033967997841,147685238794867232211216,208093121723599663137393,208093121723599663137393,208245883832855677633393,208245883832855677633393,208245883832855677633393,208245883832855677633393,246080155928033967997841,208245883832855677633393,114629234117336202216307,208093121723599663137393,208093121723599663137393,208245883832855677633393,208245883832855677633393,208245883832855677633393,208245883832855677633393,246080155928033967997841,208245883832855677633393,147685238794867232211216], extras := [] },
  { code := 400, wires := [114549700537740720867411,114549700537740720867411,246089424336067096478609,246089424336067096478609,246089424336067096478609,208282489086780264942705,245918170452788415300497,246089424336067096478609,208282489086780264942705,114549700537740720867411,114549700537740720867411,114549700537740720867411,114549700537740720867411,114549700537740720867411,208282489086780264942705,245918170452788415300497,114549700537740720867411,208282489086780264942705,114549700537740720867411,114549700537740720867411,246089424336067096478609,246089424336067096478609,246089424336067096478609,208282489086780264942705,245918170452788415300497,246089424336067096478609,208282489086780264942705,276998961644198094177410,114549700537740720867411,246089424336067096478609,246089424336067096478609,246089424336067096478609,208282489086780264942705,245918170452788415300497,246089424336067096478609,208282489086780264942705,276998961644198094177410,114549700537740720867411,114549700537740720867411,276998961644198094177410,114549700537740720867411,208282489086780264942705,245918170452788415300497,114549700537740720867411,208282489086780264942705], extras := [] },
  { code := 1417, wires := [33086548096257613889808,33086548096257613889808,208098309880266001220465,208098309880266001220465,208098309880266001220465,208191120061386851877745,208098309880266001220465,208098309880266001220465,208191120061386851877745], extras := [] },
  { code := 1421, wires := [33758803817277795074352,33758803817277795074352,245918170452788415300497,114549700537740720867411,114549700537740720867411,114549700537740720867411,220402909674178846392736,153810406762467243328097,153810406762467243328097,33758803817277795074352,33758803817277795074352,184874531269106441912624,165985065337627861057840,184874531269106441912624,184874531269106441912624,124073383862520869290256,184874531269106441912624,124073383862520869290256], extras := [] },
  { code := 1453, wires := [34348443205995747082512,34348443205995747082512,208098309880266001220465,208098309880266001220465,208098309880266001220465,208093121723599663137393,208098309880266001220465,208098309880266001220465,208093121723599663137393], extras := [] },
  { code := 1457, wires := [69287182222350199554464,69287182222350199554464,114531235779268501833827,114531235779268501833827,114531235779268501833827,114531235779268501833827,114531235779268501833827,114531235779268501833827,114531235779268501833827,114531235779268501833827], extras := [] },
  { code := 8018, wires := [69287182222350199554464,69287182222350199554464,239292375605657427247520,114531235779268501833827,114531235779268501833827], extras := [] }
]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma ok_chunk_0 : chunk_0.all (checkEntryFast gIdx fg) = true := rfl

private def chunk_1 : List CodeCertEntry := [
  { code := 8419, wires := [114628650896781578862864,184874531269106441912624,114628650896781578862864,184874531269106441912624,184874531269106441912624,33758803817277795074352,184874531269106441912624,165985065337627861057840,33758803817277795074352], extras := [] }
]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma ok_chunk_1 : chunk_1.all (checkEntryFast gIdx fg) = true := rfl

def allEntries : List CodeCertEntry :=
  chunk_0 ++ (chunk_1)

lemma allEntries_ok : allEntries.all (checkEntry gIdx) = true := by
  have hfast : allEntries.all (checkEntryFast gIdx fg) = true := by
    unfold allEntries
    exact all_append_ok ok_chunk_0 (ok_chunk_1)
  refine List.all_eq_true.mpr fun ent hent => ?_
  rw [← checkEntryFast_eq fg_ok ent]
  exact List.all_eq_true.mp hfast ent hent

private def codeList : List ℕ := [364,368,400,1417,1421,1453,1457,8018,8419]

def codeBits : ℕ := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022000000022000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma codeBits_val : codeBits = codeBitset codeList := rfl

set_option maxRecDepth 20000 in
lemma codeBits_eq : codeBits = codeBitset (allEntries.map (·.code)) :=
  codeBits_val.trans (congrArg codeBitset rfl)

private def covLeaf (labs : ℕ) : Bool :=
  autEps.any fun ep =>
    codeBits.testBit (applyEpF ep labs) || codeBits.testBit (applyEpT ep labs)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_0_0_0 : (!stepPruneOK fg ⟨2, by decide⟩ 0 || checkCodeDFS fg covLeaf 8 0) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_0_0_1 : (!stepPruneOK fg ⟨2, by decide⟩ 16 || checkCodeDFS fg covLeaf 8 16) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_0_0_2 : (!stepPruneOK fg ⟨2, by decide⟩ 32 || checkCodeDFS fg covLeaf 8 32) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_0_1_0 : (!stepPruneOK fg ⟨2, by decide⟩ 4 || checkCodeDFS fg covLeaf 8 4) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_0_1_1 : (!stepPruneOK fg ⟨2, by decide⟩ 20 || checkCodeDFS fg covLeaf 8 20) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_0_1_2 : (!stepPruneOK fg ⟨2, by decide⟩ 36 || checkCodeDFS fg covLeaf 8 36) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_0_2_0 : (!stepPruneOK fg ⟨2, by decide⟩ 8 || checkCodeDFS fg covLeaf 8 8) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_0_2_1 : (!stepPruneOK fg ⟨2, by decide⟩ 24 || checkCodeDFS fg covLeaf 8 24) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_0_2_2 : (!stepPruneOK fg ⟨2, by decide⟩ 40 || checkCodeDFS fg covLeaf 8 40) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_1_0_0 : (!stepPruneOK fg ⟨2, by decide⟩ 1 || checkCodeDFS fg covLeaf 8 1) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_1_0_1 : (!stepPruneOK fg ⟨2, by decide⟩ 17 || checkCodeDFS fg covLeaf 8 17) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_1_0_2 : (!stepPruneOK fg ⟨2, by decide⟩ 33 || checkCodeDFS fg covLeaf 8 33) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_1_1_0 : (!stepPruneOK fg ⟨2, by decide⟩ 5 || checkCodeDFS fg covLeaf 8 5) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_1_1_1 : (!stepPruneOK fg ⟨2, by decide⟩ 21 || checkCodeDFS fg covLeaf 8 21) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_1_1_2 : (!stepPruneOK fg ⟨2, by decide⟩ 37 || checkCodeDFS fg covLeaf 8 37) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_1_2_0 : (!stepPruneOK fg ⟨2, by decide⟩ 9 || checkCodeDFS fg covLeaf 8 9) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_1_2_1 : (!stepPruneOK fg ⟨2, by decide⟩ 25 || checkCodeDFS fg covLeaf 8 25) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_1_2_2 : (!stepPruneOK fg ⟨2, by decide⟩ 41 || checkCodeDFS fg covLeaf 8 41) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_2_0_0 : (!stepPruneOK fg ⟨2, by decide⟩ 2 || checkCodeDFS fg covLeaf 8 2) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_2_0_1 : (!stepPruneOK fg ⟨2, by decide⟩ 18 || checkCodeDFS fg covLeaf 8 18) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_2_0_2 : (!stepPruneOK fg ⟨2, by decide⟩ 34 || checkCodeDFS fg covLeaf 8 34) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_2_1_0 : (!stepPruneOK fg ⟨2, by decide⟩ 6 || checkCodeDFS fg covLeaf 8 6) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_2_1_1 : (!stepPruneOK fg ⟨2, by decide⟩ 22 || checkCodeDFS fg covLeaf 8 22) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_2_1_2 : (!stepPruneOK fg ⟨2, by decide⟩ 38 || checkCodeDFS fg covLeaf 8 38) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_2_2_0 : (!stepPruneOK fg ⟨2, by decide⟩ 10 || checkCodeDFS fg covLeaf 8 10) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_2_2_1 : (!stepPruneOK fg ⟨2, by decide⟩ 26 || checkCodeDFS fg covLeaf 8 26) = true := rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private lemma dfs_2_2_2 : (!stepPruneOK fg ⟨2, by decide⟩ 42 || checkCodeDFS fg covLeaf 8 42) = true := rfl

private lemma dfs_ok : checkCodeDFS fg covLeaf 11 0 = true := by
  refine checkCodeDFS_step (by decide) ?_ ?_ ?_
  · apply checkCodeDFS_or_ok; refine checkCodeDFS_step (by decide) ?_ ?_ ?_
    · exact checkCodeDFS_or_ok (checkCodeDFS_step (by decide) dfs_0_0_0 dfs_0_0_1 dfs_0_0_2)
    · exact checkCodeDFS_or_ok (checkCodeDFS_step (by decide) dfs_0_1_0 dfs_0_1_1 dfs_0_1_2)
    · exact checkCodeDFS_or_ok (checkCodeDFS_step (by decide) dfs_0_2_0 dfs_0_2_1 dfs_0_2_2)
  · apply checkCodeDFS_or_ok; refine checkCodeDFS_step (by decide) ?_ ?_ ?_
    · exact checkCodeDFS_or_ok (checkCodeDFS_step (by decide) dfs_1_0_0 dfs_1_0_1 dfs_1_0_2)
    · exact checkCodeDFS_or_ok (checkCodeDFS_step (by decide) dfs_1_1_0 dfs_1_1_1 dfs_1_1_2)
    · exact checkCodeDFS_or_ok (checkCodeDFS_step (by decide) dfs_1_2_0 dfs_1_2_1 dfs_1_2_2)
  · apply checkCodeDFS_or_ok; refine checkCodeDFS_step (by decide) ?_ ?_ ?_
    · exact checkCodeDFS_or_ok (checkCodeDFS_step (by decide) dfs_2_0_0 dfs_2_0_1 dfs_2_0_2)
    · exact checkCodeDFS_or_ok (checkCodeDFS_step (by decide) dfs_2_1_0 dfs_2_1_1 dfs_2_1_2)
    · exact checkCodeDFS_or_ok (checkCodeDFS_step (by decide) dfs_2_2_0 dfs_2_2_1 dfs_2_2_2)

lemma codesCovered_ok : ∀ code, validCode gIdx code = true →
    ∃ σ ∈ auts, ∃ flip : Bool,
      (codeBitset (allEntries.map (·.code))).testBit (applyAutCode gIdx σ flip code) = true := by
  rw [← codeBits_eq]
  exact fastCodeCov_sound fg_ok autEps_ok dfs_ok

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenCertsG21
