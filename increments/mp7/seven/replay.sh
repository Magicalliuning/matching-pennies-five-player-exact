#!/usr/bin/env bash
# Invoke inside a Lean 4.33.1 Mathlib environment with LEAN_PATH set.
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
out=$(mktemp -d)
echo "Fresh build in $out"
(cd src && sha256sum --quiet -c ../SHA256SUMS)
cp src/*.lean "$out/"
cd "$out"
export LEAN_PATH="$PWD:${LEAN_PATH:?use lake env, or set an absolute Mathlib search path}"
lean --version
while IFS= read -r mod; do
  echo "$mod"
  lean -j1 -M6144 -o "$mod.olean" "$mod.lean"
done < "$root/modules"
lean -j1 -M6144 -o CheckA12.olean CheckA12.lean | tee axioms.txt
python3 "$root/check.py" axioms.txt
lean -j1 -M6144 CheckMeasurable.lean
lean -j1 -M6144 -o Rebalance.olean Rebalance.lean
lean -j1 -M6144 -o HighTriangle.olean HighTriangle.lean
lean -j1 -M6144 -o TipTest.olean TipTest.lean
lean -j1 -M6144 -o CheckTip.olean CheckTip.lean
lean -j1 -M6144 -o HarmonicFees.olean HarmonicFees.lean
lean -j1 -M6144 -o HarmonicCut.olean HarmonicCut.lean
lean -j1 -M6144 -o HarmonicTilt.olean HarmonicTilt.lean
lean -j1 -M6144 -o HarmonicGate.olean HarmonicGate.lean
lean -j1 -M6144 -o HarmonicZone.olean HarmonicZone.lean
lean -j1 -M6144 -o HarmonicBox.olean HarmonicBox.lean
lean -j1 -M6144 -o HarmonicResult.olean HarmonicResult.lean
lean -j1 -M6144 -o CheckBand.olean CheckBand.lean
lean -j1 -M6144 -o OuterCert.olean OuterCert.lean
lean -j1 -M6144 -o OuterLaw.olean OuterLaw.lean
lean -j1 -M6144 -o OuterData.olean OuterData.lean
lean -j1 -M6144 -o OuterPrice.olean OuterPrice.lean
lean -j1 -M6144 -o OuterWing.olean OuterWing.lean
lean -j1 -M6144 -o OuterResult.olean OuterResult.lean
lean -j1 -M6144 -o CheckOuter.olean CheckOuter.lean
lean -j1 -M6144 -o BoxBand.olean BoxBand.lean
lean -j1 -M6144 -o BandBudget.olean BandBudget.lean
lean -j1 -M6144 -o BandShape.olean BandShape.lean
lean -j1 -M6144 -o BandWings.olean BandWings.lean
lean -j1 -M6144 -o BandAssembly.olean BandAssembly.lean
lean -j1 -M6144 -o BandResult.olean BandResult.lean
lean -j1 -M6144 -o CheckBroad.olean CheckBroad.lean
lean -j1 -M6144 -o ExtremeLaw.olean ExtremeLaw.lean
lean -j1 -M6144 -o ExtremeDrop.olean ExtremeDrop.lean
lean -j1 -M6144 -o ExtremePrice.olean ExtremePrice.lean
lean -j1 -M6144 -o ExtremeResult.olean ExtremeResult.lean
lean -j1 -M6144 -o CheckTrigger.olean CheckTrigger.lean
lean -j1 -M6144 -o OddsTree.olean OddsTree.lean
lean -j1 -M6144 -o OddsShape.olean OddsShape.lean
lean -j1 -M6144 -o OddsBudget.olean OddsBudget.lean
lean -j1 -M6144 -o OddsWings.olean OddsWings.lean
lean -j1 -M6144 -o OddsReduce.olean OddsReduce.lean
lean -j1 -M6144 -o OddsTilt.olean OddsTilt.lean
lean -j1 -M6144 -o OddsCentral.olean OddsCentral.lean
lean -j1 -M6144 -o OddsNear.olean OddsNear.lean
lean -j1 -M6144 -o OddsGame.olean OddsGame.lean
lean -j1 -M6144 -o OddsResult.olean OddsResult.lean
lean -j1 -M6144 -o CheckOdds.olean CheckOdds.lean
lean -j1 -M6144 -o ResidualGraph.olean ResidualGraph.lean
lean -j1 -M6144 -o ResidualNet.olean ResidualNet.lean
lean -j1 -M6144 -o ResidualWitness.olean ResidualWitness.lean
lean -j1 -M6144 -o CheckResidual.olean CheckResidual.lean
lean -j1 -M6144 -o Alternating.olean Alternating.lean
lean -j1 -M6144 -o SquarePins.olean SquarePins.lean
lean -j1 -M6144 -o SquareFaces.olean SquareFaces.lean
lean -j1 -M6144 -o SquareCorner.olean SquareCorner.lean
lean -j1 -M6144 -o SquareCount.olean SquareCount.lean
lean -j1 -M6144 -o SquareResult.olean SquareResult.lean
lean -j1 -M6144 -o CheckSquare.olean CheckSquare.lean
lean -j1 -M6144 -o SupportCount.olean SupportCount.lean
lean -j1 -M6144 -o ColourCover.olean ColourCover.lean
lean -j1 -M6144 -o ColourCount.olean ColourCount.lean
lean -j1 -M6144 -o CheckColour.olean CheckColour.lean
lean -j1 -M6144 -o MajorityCert.olean MajorityCert.lean
lean -j1 -M6144 -o MajorityGate.olean MajorityGate.lean
lean -j1 -M6144 -o MajorityCylinder.olean MajorityCylinder.lean
lean -j1 -M6144 -o MajorityPrice.olean MajorityPrice.lean
lean -j1 -M6144 -o MajorityResult.olean MajorityResult.lean
lean -j1 -M6144 -o MajorityCount.olean MajorityCount.lean
lean -j1 -M6144 -o CheckMajority.olean CheckMajority.lean
lean -j1 -M6144 -o QuarticCert.olean QuarticCert.lean
lean -j1 -M6144 -o QuarticPair.olean QuarticPair.lean
lean -j1 -M6144 -o QuarticBlock.olean QuarticBlock.lean
lean -j1 -M6144 -o QuarticSplit.olean QuarticSplit.lean
lean -j1 -M6144 -o CheckQuartic.olean CheckQuartic.lean
lean -j1 -M6144 -o PackLead.olean PackLead.lean
lean -j1 -M6144 -o PackThree.olean PackThree.lean
lean -j1 -M6144 -o CheckPacking.olean CheckPacking.lean
lean -j1 -M6144 -o WingOptimize.olean WingOptimize.lean
lean -j1 -M6144 -o GateThreshold.olean GateThreshold.lean
lean -j1 -M6144 -o WingPrices.olean WingPrices.lean
lean -j1 -M6144 -o WingNetwork.olean WingNetwork.lean
lean -j1 -M6144 -o CheckWing.olean CheckWing.lean
lean -j1 -M6144 -o TieRoots.olean TieRoots.lean
lean -j1 -M6144 -o TieCost.olean TieCost.lean
lean -j1 -M6144 -o TieCheck.olean TieCheck.lean
lean -j1 -M6144 -o TieNetwork.olean TieNetwork.lean
lean -j1 -M6144 -o CheckTies.olean CheckTies.lean
lean -j1 -M6144 -o ArmVariance.olean ArmVariance.lean
lean -j1 -M6144 -o ArmAverage.olean ArmAverage.lean
lean -j1 -M6144 -o ArmLoss.olean ArmLoss.lean
lean -j1 -M6144 -o ArmNetwork.olean ArmNetwork.lean
lean -j1 -M6144 -o CheckArm.olean CheckArm.lean
lean -j1 -M6144 -o ClashScalar.olean ClashScalar.lean
lean -j1 -M6144 -o ClashPayment.olean ClashPayment.lean
lean -j1 -M6144 -o ClashPin.olean ClashPin.lean
lean -j1 -M6144 -o ClashNetwork.olean ClashNetwork.lean
lean -j1 -M6144 -o CheckClash.olean CheckClash.lean
lean -j1 -M6144 -o ShiftPoly.olean ShiftPoly.lean
lean -j1 -M6144 -o ShiftScalar.olean ShiftScalar.lean
lean -j1 -M6144 -o ShiftRows.olean ShiftRows.lean
lean -j1 -M6144 -o ShiftBound.olean ShiftBound.lean
lean -j1 -M6144 -o CheckShift.olean CheckShift.lean
lean -j1 -M6144 -o ClashStar.olean ClashStar.lean
lean -j1 -M6144 -o TipPair.olean TipPair.lean
lean -j1 -M6144 -o TipInterval.olean TipInterval.lean
lean -j1 -M6144 -o TipNetwork.olean TipNetwork.lean
lean -j1 -M6144 -o CheckTipPair.olean CheckTipPair.lean
cp "$root/../signed-pairs/"{SignedPair,SignedRealize,SignedPeel}.lean .
sha256sum --quiet -c "$root/signed.SHA256SUMS"
lean -j1 -M6144 -o SupportSort.olean SupportSort.lean
lean -j1 -M6144 -o SupportBinary.olean SupportBinary.lean
lean -j1 -M6144 -o SupportPair.olean SupportPair.lean
lean -j1 -M6144 -o SignedPair.olean SignedPair.lean
lean -j1 -M6144 -o SignedRealize.olean SignedRealize.lean
lean -j1 -M6144 -o SignedPeel.olean SignedPeel.lean
lean -j1 -M6144 -o StrictPass.olean StrictPass.lean
lean -j1 -M6144 -o StrictNetwork.olean StrictNetwork.lean
lean -j1 -M6144 -o CheckStrict.olean CheckStrict.lean
lean -j1 -M6144 -o HalfBase.olean HalfBase.lean
lean -j1 -M6144 -o HalfSep.olean HalfSep.lean
lean -j1 -M6144 -o HalfLeg.olean HalfLeg.lean
lean -j1 -M6144 -o HalfGrid.olean HalfGrid.lean
lean -j1 -M6144 -o HalfTwo.olean HalfTwo.lean
lean -j1 -M6144 -o HalfJoint.olean HalfJoint.lean
lean -j1 -M6144 -o HalfExtra.olean HalfExtra.lean
lean -j1 -M6144 -o HalfMultiply.olean HalfMultiply.lean
lean -j1 -M6144 -o HalfSplit.olean HalfSplit.lean
lean -j1 -M6144 -o HalfProduct.olean HalfProduct.lean
lean -j1 -M6144 -o HalfLift.olean HalfLift.lean
lean -j1 -M6144 -o HalfBound.olean HalfBound.lean
lean -j1 -M6144 -o CheckHalf.olean CheckHalf.lean
