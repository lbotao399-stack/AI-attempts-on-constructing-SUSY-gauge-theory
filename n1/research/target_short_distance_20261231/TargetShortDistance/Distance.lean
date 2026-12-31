import TargetShortDistance.Pair
import TargetShortDistance.ReflectedFree

/-! Step 22 from the running charged plane and comparison inequalities for the average. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

open scoped ComplexOrder

/-- Free estimates on the average only. The window can be taken narrow enough
before taking any limit in the scale. -/
structure Data (o : Ops V) (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V) where
  scales : Scales
  run : Running scales
  kernel : PlaneKernel
  regular : separatedPlane kernel
  reflected : (gram (spot kernel)).PosDef
  charged : ∃ᶠ p in atTop, EvenBounds o G j run p (average2 kernel p)
  components : Components
  magnetic : Two
  spinor : Two
  b : ℂ
  f : ℂ
  magneticLaw : Axis magnetic b 4
  spinLaw : Axis spinor f 3
  magnetic_ne : b ≠ 0
  spin_ne : f ≠ 0
  odd : ∃ᶠ p in atTop, OddBounds o G j scales components magnetic spinor p

theorem Data.bilinear (H : Data o G j) (h : Away G) : PairClaim o G j := by
  have n := narrow_rank H.regular H.reflected H.run.nonzero
  obtain ⟨p,b,e⟩ := (H.charged.and_eventually n).exists
  exact b.result h e

theorem Data.defect (H : Data o G j) : WickClaim o G j :=
  wick H.magneticLaw H.spinLaw H.magnetic_ne H.spin_ne H.odd

theorem short (h : Away G) (H : Data o G j) : ShortDistance o G j :=
  clauses.mpr ⟨H.bilinear h,H.defect⟩

#print axioms TargetReconstruction.ShortTest.short

end
end TargetReconstruction.ShortTest
