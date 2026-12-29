import XuGap.OriginalU10SlabPhysicalRead851
import XuGap.ActualCommonRNOriginalPhysicalSlabOdd
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz
variable {H ι X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [MeasurableSpace X] {S:JointSpectrum H}
 (F:ContinuumFields S.resolution ι) (M:ι→OriginalU06HeatFamily851 S)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (hU:∀ x,Commute F.grade.sign (S.U x))
 (i:ι) (hi:F.parity i=true)
 (μ:Measure X) (f:X→ℂ) (l r d:X→ℝ) (y:X→Momentum)
 (hl:∀ x,0≤l x) (hr:∀ x,0<r x) (hd:∀ x,0≤d x)
 (O:H→L[ℂ]H)
 (hRead:∀ u v:H,⟪u,O v⟫_ℂ=
   ∫ x,f x*⟪u,originalU10SlabPointKernel851 (M i) (l x) (r x) (d x) (y x) v⟫_ℂ ∂μ)
include hM hU hi hl hr hd hRead in
/-- Exact same slab kernel and profile is odd under the literal
original physical grade, not a separate grading assignment. -/
theorem actualOriginalSlabGradeRead:
    F.grade.sign*O= -(O*F.grade.sign):=by
  let A:=fun x=>S.read (originalWordHeatSymbol851 (l x))*S.move (y x)
  let B:=fun x=>S.move (-y x)*S.read (originalWordHeatSymbol851 (d x))
  have hBnd(j:ℕ):Commute F.grade.sign (S.resolution.band j):=
    actualSectorsReadComm S F.grade.sign hU (slice_bounded j)
  have hH(t:ℝ)(ht:0<t):Commute F.grade.sign (S.read (originalWordHeatSymbol851 t)):=
    actualSectorsReadComm S F.grade.sign hU (originalWordHeatBounded851 ht.le)
  have hA(x:X):Commute F.grade.sign (A x):=
    (actualSectorsReadComm S F.grade.sign hU (originalWordHeatBounded851 (hl x))).mul_right (hU _)
  have hB(x:X):Commute F.grade.sign (B x):=
    (hU _).mul_right (actualSectorsReadComm S F.grade.sign hU (originalWordHeatBounded851 (hd x)))
  apply actualRNOriginalPhysicalSlabOdd F M hM hBnd hH μ i hi r hr A B hA hB O f
  intro u v
  rw [hRead]
  apply integral_congr_ae
  filter_upwards [] with x
  dsimp [A,B,originalU10SlabPointKernel851]
#print axioms actualOriginalSlabGradeRead
end XuGap.NativeSchwartz
