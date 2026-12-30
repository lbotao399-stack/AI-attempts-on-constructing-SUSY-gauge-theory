import Recovered.Direction

/-! Actual words on the two patches. Their comparison with the microscopic law is a separate step. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
open XuGap.MagneticFock947
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualMagneticGraphProjector
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {p : PatchChoice} {S : MagneticScales} {d : Caps}
variable {a r J D e W b : ℝ} {U V : Config S.n}
variable {t : Scale p S d a r J D e W} {z : Table d S.n a}
variable {q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)}
variable {h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)}
open XuGap.NativePTransitions947 (Mat)
open scoped Matrix.L2OpNorm
variable {G B β : ℝ}
variable {g : Law p.s S d} {k : ℕ}

structure Source (t : Scale p S d a r J D e W) (z : Table d S.n a) (g : Law p.s S d)
    (k : ℕ) (q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)) where
  stencils : List Stencil
  normalized : normalizedTest stencils
  paths : shortList stencils S.x D
  mass : stencilMass stencils ≤ J
  words : Increments S.n
  control : NormalTerms (pairBand t z q k) p.D p.s stencils
    (gridProbe S.n 0 (3^p.j)) (gridProbe S.n Real.pi (3^p.j)) words e
  reserve : restBound g U

structure EmptyData (t : Scale p S d a r J D e W) (z : Table d S.n a) (g : Law p.s S d)
    (k : ℕ) (h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)) where
  words : WordSum S.n
  control : wordCost (vacuumRadius (flatBand t z h k) vacuumD) words ≤
    W*((S.n:ℝ)^4*(unitGrowth S.x/S.x))
  reserve : restBound g V

def pairSeries (M : Source t z g k q) : ℕ → ℝ :=
  let i := selected t z q k
  compensated S (g.logValue z U) (pairFrame t z q k).T
    (fourColumns i.left i.right) M.words

def emptySeries (E : EmptyData t z g k h) (j : ℕ) : ℝ :=
  Real.exp (g.logValue z V) * (vacuumPart (flatFrame t z h k).T E.words j).re

theorem empty_point (f : radius p.s*(S.n:ℝ)⁻¹^2 ≤ 1/960) (E : EmptyData t z g k h) :
    ∃ y : ℝ, vacuumMargin S ≤ y ∧ Tendsto (emptySeries E) atTop (𝓝 y) := by
  obtain ⟨b,l,v⟩ := vacuum_converges (flat_check t z h k) (flatFrame t z h k).order
    (E.control.trans t.empty.small)
  exact ⟨Real.exp (g.logValue z V)*b.re,
    mul_le_mul (Real.exp_le_exp.mpr (flat_log t z f h E.reserve))
      v (half_pos (flat_volume_pos _)).le (Real.exp_pos _).le,
    ((Complex.continuous_re.tendsto b).comp l).const_mul _⟩

#print axioms XuGap.MagneticGrid.Recovered.Source
#print axioms XuGap.MagneticGrid.Recovered.EmptyData
#print axioms XuGap.MagneticGrid.Recovered.pairSeries
#print axioms XuGap.MagneticGrid.Recovered.emptySeries
#print axioms XuGap.MagneticGrid.Recovered.empty_point

end XuGap.MagneticGrid.Recovered
end
