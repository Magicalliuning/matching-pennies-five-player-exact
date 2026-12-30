import TenWitness
import TenMeasure
open OMA.S_matching_pennies_pairwise_shared_dice
open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse
#print axioms Bundles.Profile.eight_inputs
#print axioms Bundles.Profile.path_omit
#print axioms Bundles.Profile.matching_omit
#print axioms Bundles.Profile.fits_of_omit
#print axioms Bundles.Profile.disjoint_case
#print axioms Bundles.Profile.adjacent_case
#print axioms Bundles.Profile.classify
#print axioms Bundles.Profile.projected_le
#print axioms Bundles.Profile.witness_bit
#print axioms Bundles.Profile.directed_projection
#print axioms Bundles.Profile.weighted
#print axioms SixEdge.reduce_to_binK
#print axioms Bundles.Profile.on_five
#print axioms Bundles.Profile.layout_bound
#print axioms Bundles.Profile.reduce_eight
#print axioms EightFive.five_sparse
#print axioms EightFive.five_liveIn_ge_nine
#print axioms EightFive.five_binary
#print axioms EightFive.seven_at_nine
#print axioms OddKernel.nine_floor
#print axioms OddKernel.at_nine
#print axioms Seven.TenCore.shared_nine
#print axioms Seven.TenCore.branch
#print axioms Seven.TenCore.ten
#print axioms Seven.TenCore.paired_shapes
#print axioms Seven.TenCore.pair_window
#print axioms Seven.Residual.ten_iff
#print axioms Seven.Residual.seven_ten_iff
#print axioms Seven.TenCore.on_binary
#print axioms Seven.TenCore.uncovered
#print axioms Seven.TenCore.covered_of_improvement
#print axioms Seven.TenCore.measurable_ten
#check EightFive.five_sparse
#check OddKernel.nine_floor
#check OddKernel.at_nine
#check Seven.TenCore.ten
#check Seven.TenCore.branch
#check Seven.TenCore.paired_shapes
#check Seven.TenCore.measurable_ten
#check Seven.Residual.ten_iff
#check Seven.Residual.seven_ten_iff

example {n k : ℕ} (p : Die n → I) (t : Table n) {S : Finset (Fin n)} (a : I)
    (he : n=S.card+2*k) (hs : S.card=5) (hc : (liveIn p S).card≤8)
    {w : ℝ} (hw : IsGreatest (groupPairsValues ((n-3)/2)) w) :
    min ((a:ℝ)^k*col p t S true) ((1-(a:ℝ))^k*col p t S false)≤w := by
  rw [show (n-3)/2=k+1 by omega] at hw
  exact EightFive.five_sparse p t hs hc a hw

example : IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
    ¬∃ j ∈ Set.Ioo (0:ℝ) 1, Seven.rootEq j ∧ Seven.Residual.TenCounter j :=
  Seven.Residual.seven_ten_iff

example (f : Profile 7) (hf : ∀ i, Measurable (f i)) (E : Finset (Die 7))
    (h : ∀ i (x y : Ω 7), (∀ d∈E,x d=y d) →
      f i (fun d => x d.val)=f i (fun d => y d.val))
    (hopt : value 7=min (probAllHeads f) (probAllTails f))
    (hne : ¬IsGreatest (groupPairsValues ((7-3)/2)) (value 7)) :
    10≤E.card :=
  Seven.TenCore.measurable_ten hf h hopt.le hne
