import TargetShortDistance.Sector
import TargetShortDistance.PlaneRank
import TargetShortDistance.Fermions

/-! Step 22 with the chiral and magnetic free contractions evaluated in the target conventions. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

/-- These are comparisons of the average. Rank, non-Wick behaviour, the
choice of windows and the coefficients of the inverse matrix are consequences. -/
structure Estimates (o : Ops V) (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V) where
  scales : Scales
  run : Running scales
  Z : Rotation
  b : ℂ
  c : ℝ
  magnetic : b ≠ 0
  fermion : c ≠ 0
  charged : ∃ᶠ p in atTop, EvenBounds o G j run p (average2 (freePlane c) p)
  strength : ∃ᶠ p in atTop, OddBounds o G j scales (magneticRow Z) (magneticK b) (spinK c) p

def Estimates.data (e : Estimates o G j) : Data o G j where
  scales := e.scales
  run := e.run
  kernel := freePlane e.c
  regular := plane_regular _
  reflected := gram_positive e.fermion
  charged := e.charged
  components := magneticRow e.Z
  magnetic := magneticK e.b
  spinor := spinK e.c
  b := e.b
  f := 2 * (e.c:ℂ)
  magneticLaw := magnetic_axis _
  spinLaw := spin_axis _
  magnetic_ne := e.magnetic
  spin_ne := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr e.fermion)
  odd := e.strength

theorem step22 (E : Euclidean o G) (e : Estimates o G j) : ShortDistance o G j :=
  short (away E) e.data

theorem step22_sector {T : Theory V} {W : Wightman o T} {S : Type} [MeasurableSpace S]
    {P : Measure S} {F : S → Theory V} (hc : Continues T G) (dec : Decomposes o T W P F)
    (E : Euclidean o G) (e : Estimates o G j) :
    ∀ᵐ u ∂P, LogarithmicPair ((F u).seen j) ∧ WickDefect ((F u).seen j) :=
  sectors hc dec (away E) e.data

#print axioms TargetReconstruction.ShortTest.step22
#print axioms TargetReconstruction.ShortTest.step22_sector

end
end TargetReconstruction.ShortTest
