import SyncWitness
open OMA.S_matching_pennies_pairwise_shared_dice
open Seven BinaryReduction BinaryReduction.Rigidity
#print axioms Seven.Least.high
#print axioms Seven.Least.low
#print axioms Seven.Sync.crossing
#print axioms Seven.Sync.copy_mix
#print axioms Seven.Sync.strict
#print axioms Seven.Sync.joined_positive
#print axioms Seven.Sync.column_le
#print axioms Seven.Sync.both
#print axioms Seven.Sync.inevitable
#print axioms Seven.Sync.necessary
#print axioms Seven.Sync.blocked
#print axioms Seven.Residual.sync_iff
#print axioms Seven.Residual.seven_sync_iff
#check Seven.Sync.both
#check Seven.Sync.inevitable
#check Seven.Residual.sync_iff
#check Seven.Residual.seven_sync_iff
example {p : Bias} {t : Tab} {w : ℝ} (h : Least p t (value 7) w)
    (d e : Axis) (hd : d∈live p) (he : e∈live p) (hne : d≠e) (ρ : Axis → Axis) :
    ∃ (x y : Roll) (i : Fin 7), Wins t p true x ∧ Wins t p false y ∧
      x d=x e ∧ y d=y e ∧ ∀ j∈live p, j≠e → i∈(ρ j).val → x j=y j :=
  Sync.inevitable h hd he hne ρ
example : IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
    ¬∃ j ∈ Set.Ioo (0:ℝ) 1, Seven.rootEq j ∧ Residual.SyncCounter j :=
  Seven.Residual.seven_sync_iff
