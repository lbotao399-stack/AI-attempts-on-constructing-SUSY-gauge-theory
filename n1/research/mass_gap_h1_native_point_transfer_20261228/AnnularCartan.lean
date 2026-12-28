import D4Bridge.AnnularOperators

/-! The velocity matrix is evaluated from the same left Cartan path as the tensor Ward identity. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate ContDiff ENat

set_option synthInstance.maxHeartbeats 180000

def annularCartan : RotationTests AnnularShape where
  p i := annularD i 0
  d i := annularD i 1
  z i := annularX i 0
  y i := annularX i 1
  pz i j f := by simpa using annular_commutes i 0 j 0 f
  py i j f := by simpa using annular_commutes i 0 j 1 f
  dy i j f := by simpa using annular_commutes i 1 j 1 f
  dz i j f := by simpa using annular_commutes i 1 j 0 f
  pf i := annularF i 0
  df i := annularF i 1
  pp := annular_cross 1 0 0 0
  dd := annular_cross 1 1 0 1
  pd i j := annular_cross i 0 j 1
  M i j := cartanPath.vel (spinUnit j) i
  traceless := by simp [cartanPath,spinUnit,Pi.single_apply]

theorem cartan_read (i : Fin 2) (v : WeylPair) :
    annularCartan.M i 0 * v 0 + annularCartan.M i 1 * v 1 = cartanPath.vel v i := by
  fin_cases i <;> simp [annularCartan,cartanPath,spinUnit,Pi.single_apply]

#print axioms XuGap.NativeSchwartz.annularCartan
#print axioms XuGap.NativeSchwartz.cartan_read
end XuGap.NativeSchwartz
