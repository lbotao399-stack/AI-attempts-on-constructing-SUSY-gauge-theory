import ActualStaticSharpWeightedMassJan02

/-! Exact same original static label majorant used by the
actual master, at ANY physical z on its literal dependent
shape transport. Common analytic labelled envelope gives
the positive weighted row/column before the actual nine
path composition. No compact envelope value, signed aggregate
or new path label. Source candidate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped ENNReal Matrix Matrix.Norms.L2Operator
noncomputable section
variable {I J Read Z:Type}
variable (A:Z→ActualCountableColorPath I J Read)(z0:Z)
variable (iso:∀z,ActualOldColorPathLiftIso432 (A z0) (A z))
variable (finitePrice:∀i j p,∃b:ℝ,∀z,‖(A z).coeff i j ((iso z).shape i j p)‖≤b)
variable (analytic:∀i j,(A z0).Path i j→ℝ)
variable (hAnalytic:∀z i j p,‖(A z).coeff i j ((iso z).shape i j p)‖≤analytic i j p)

theorem actualExplicitStaticSharpTransportedBothCapJan02(B:ℝ≥0∞)
    (hRow:∀i, (∑'j:J,∑'p:(A z0).Path i j,
      ENNReal.ofReal ((A z0).weight i j p*analytic i j p))≤B)
    (hCol:∀j, (∑'i:I,∑'p:(A z0).Path i j,
      ENNReal.ofReal ((A z0).weight i j p*analytic i j p))≤B)
    (z:Z):
    (∀i,(∑'j:J,∑'p:(A z0).Path i j,
      ENNReal.ofReal ((A z0).weight i j p*
        (actualStaticBlockMajorantJan02 A z0 iso finitePrice z).price i j
          ((iso z).shape i j p)))≤B)∧
    (∀j,(∑'i:I,∑'p:(A z0).Path i j,
      ENNReal.ofReal ((A z0).weight i j p*
        (actualStaticBlockMajorantJan02 A z0 iso finitePrice z).price i j
          ((iso z).shape i j p)))≤B):=by
  simp_rw [actualStaticBlockMajorantSamePriceJan02]
  exact actualStaticSharpWeightedBothCapJan02 A z0 iso (A z0).weight
    (A z0).weight_nonneg analytic hAnalytic B hRow hCol

end
end Step17Source.Occupied.Marked
