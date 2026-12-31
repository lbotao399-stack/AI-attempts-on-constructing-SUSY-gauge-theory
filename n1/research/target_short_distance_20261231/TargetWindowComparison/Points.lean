import TargetWindowComparison.Bilinear
import TargetWindowComparison.FermionTests
import TargetShortDistance.Sector

/-! From finitely many compact sets of rescaled point configurations to the native interaction and target. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

structure PointTests (o : Ops V) (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V) where
  s : Scales
  a : Running s
  Z : Rotation
  b : ℂ
  c : ℝ
  hb : b ≠ 0
  hc : c ≠ 0
  plane : PlaneTests o G j a c
  four : FourTests o G j s Z b c

theorem point_short (E : Away G) (P : PointTests o G j) : ShortDistance o G j :=
  ⟨P.plane.bilinear E P.hc,P.four.defect E P.hb P.hc⟩

theorem point_sectors {T : Theory V} {W : Wightman o T} {S : Type} [MeasurableSpace S]
    {P : Measure S} {F : S → Theory V} (hc : Continues T G) (dec : Decomposes o T W P F)
    (E : Away G) (H : PointTests o G j) :
    ∀ᵐ u ∂P, LogarithmicPair ((F u).seen j) ∧ WickDefect ((F u).seen j) :=
  interactionFromAverage V o G j T W hc (point_short E H) S P F dec

#print axioms TargetReconstruction.ShortTest.point_short
#print axioms TargetReconstruction.ShortTest.point_sectors

end
end TargetReconstruction.ShortTest
