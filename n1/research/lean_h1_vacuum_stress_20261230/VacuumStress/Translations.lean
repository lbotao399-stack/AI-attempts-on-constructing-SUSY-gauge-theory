import VacuumTests.Gap

/-! The translation probe of a compact chart label is another compact-field polynomial. The generator itself need not be a local polynomial. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumStress

set_option maxHeartbeats 600000

open NativeSchwartz VacuumTests

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}

theorem chart_derivative (C : MultipletChart Z F) (i j : Fin 2) (p : Bool)
    (v : V) {g : SpaceTest} (hg : HasCompactSupport ⇑g) :
    Z.fields.susy.deriv i j (Z.fields.smear (C.label p v) g).act =
      (Z.fields.smear (C.label p (F.deriv i j v)) g).act := by
  rw [← C.sample g hg,← C.sample g hg,map_add,map_smul,F.hd,F.hd]

theorem moment_action (C : MultipletChart Z F) (i j : Fin 2) (p : Bool)
    (v : V) {g : SpaceTest} (hg : HasCompactSupport ⇑g) :
    probeWord (Z.fields.smear (C.label p v) g).act (bispinor Z.fields.susy.P i j) =
      (Z.fields.smear (C.label p (F.deriv i j v)) g).act := by
  rw [← chart_derivative C i j p v hg]
  rfl

theorem pauli_mem (j : Fin 4) {v : SpinSlot → Module.End ℂ J.resolution.smooth}
    (h : ∀ r, v r ∈ polynomials Z.fields) :
    pauliRead j v ∈ polynomials Z.fields := by
  let A := polynomials Z.fields
  unfold pauliRead
  split_ifs <;> apply A.smul_mem <;>
    first | exact A.add_mem (h _) (h _) | exact A.sub_mem (h _) (h _)

#print axioms XuGap.VacuumStress.chart_derivative
#print axioms XuGap.VacuumStress.moment_action
#print axioms XuGap.VacuumStress.pauli_mem

end XuGap.VacuumStress
