import XuGap.CurrentReality
import XuGap.AdjointIntegral

/-!
# The conjugate spinor and the second physical orbit
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} {s f b : V} {v : ℂ} {u z : WeylPair}
  {K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H} {w : Momentum} {R S : ℝ} {χ : CompactTransfer}
open ContinuousLinearMap
variable {c δ : ℝ}

omit [CompleteSpace H] in
theorem spinor_rows (A : CompressedSpinor H) (u y : WeylPair) (c : ℝ) :
    A u y y c =
      u 0 • A (spinUnit 0) y y c + u 1 • A (spinUnit 1) y y c := by
  have k : u = u 0 • spinUnit 0 + u 1 • spinUnit 1 := by
    ext i
    fin_cases i <;> simp [spinUnit,Pi.single_apply]
  conv_lhs => rw [k]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    Pi.add_apply,Pi.smul_apply]

theorem MultipletChart.realTests.ray (h : C.realTests) (u : WeylPair) (hc : 0 ≤ c) :
    adjoint (onRay C.primary u c) = Complex.I • onRay C.secondary (conj u) c := by
  rw [onRay,onRay,starRingEnd_self_apply,spinor_rows,spinor_rows C.secondary,
    map_add,map_smulₛₗ,map_smulₛₗ,h.column 0 u hc,h.column 1 u hc,
    smul_comm _ Complex.I,smul_comm _ Complex.I,← smul_add]
  rfl

theorem MultipletChart.realTests.orbit (h : C.realTests) (u : WeylPair) (hc : 0 ≤ c)
    (w : Momentum) :
    adjoint (Z.shell.orbit C.primary u c w) =
      Complex.I • Z.shell.orbit C.secondary (conj u) c w := by
  rw [ShellTranslations.orbit,ShellTranslations.orbit,Z.shift_adjoint,h.ray u hc,map_smul]

#print axioms XuGap.spinor_rows
#print axioms XuGap.MultipletChart.realTests.ray
#print axioms XuGap.MultipletChart.realTests.orbit

end XuGap
