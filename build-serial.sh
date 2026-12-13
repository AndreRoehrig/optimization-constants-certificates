#!/usr/bin/env bash
# After fetching the Mathlib cache, compile one local module per Lake call.
# Use bash build-serial.sh from the project root on a memory-limited machine.
set -euo pipefail
export LEAN_NUM_THREADS=2
modules=(
  HeilbronnStatement
  CompositeWindow
  DeterminantCoefficients
  RowCoefficientBounds
  DigitDesign
  GiraudinAuxiliaryCap
  GiraudinAuxiliaryWeights
  GiraudinCRTLifting
  GiraudinLiftingProbability
  GiraudinMoment
  GiraudinPrimeOrbit
  GiraudinProductMarginals
  HomogeneousGeometry
  Interpolation
  SavingExponent
  CompositeDeterminant
  FiniteFieldNorm
  GiraudinIntegerSampling
  GiraudinSlabLaw
  GiraudinPrimeSmith
  GridBridge
  EncodingIdentity
  GiraudinOrbitSampling
  GiraudinPairCount
  GiraudinSlabBounds
  GiraudinFixedDet
  GiraudinAlteration
  GiraudinControlColumn
  GiraudinCompositeOrbit
  AreaSymmetry
  GiraudinLabelProbability
  GiraudinRows
  GiraudinLift
  GiraudinGlobalProbability
  GiraudinPrimeParameters
  GiraudinValuation
  GiraudinTailTransfer
  GiraudinMomentApplication
  GiraudinBadLifts
  GiraudinCompositeSmith
  GiraudinCompositeLattice
  GiraudinCompositeMoment
  GiraudinShellGeometry
  GiraudinZeroCount
  GiraudinFiveOne
  GiraudinScales
  GiraudinTripleCount
  GiraudinCardinality
  GiraudinRayPartners
  GiraudinSampleLaw
  GiraudinConfiguration
  GiraudinFamily
)
for name in "${modules[@]}"; do
  printf 'Checking %s\n' "$name"
  lake build "+Submission.$name"
done
lake build
