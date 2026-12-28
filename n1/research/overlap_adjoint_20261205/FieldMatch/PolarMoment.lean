import DescendantAlgebra
import XuGap.PointMixed

/-!
# First descent with Xu's two complementary dotted spinors

The column of the odd one-form is the variation of the axial current
with coefficient −1/(2 c_X). The derivative is the commutator with
the corresponding bounded spinor component of momentum.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} (C : MultipletChart Z₀ F) {e : ℝ}

theorem column_odd (F : PointMultiplet Z₀.fields.susy V τ) (i : Fin 2) (y : WeylPair) :
    SingleParity F true (F.polarA y i y) := by
  have a : SingleParity F false (F.rightHook.j i y) :=
    ((F.current_parity i 0).scale (y 0)).add ((F.current_parity i 1).scale (y 1))
  exact (((a.bar 0).scale (y 0)).add ((a.bar 1).scale (y 1))).scale _

theorem polar_derivative (he : 0 ≤ e) (i : Fin 2) (y : WeylPair) (p : Bool) (v : V) :
    C.part p e (F.rightHook.p i y v) =
      bandTranslate (polar_moment J i y e) (C.part p e v) := by
  change C.part p e (y 0 • F.deriv i 0 v + y 1 • F.deriv i 1 v) =
    translationAction (polar_moment J i y e) (C.part p e v)
  rw [map_add,map_smul,map_smul,C.part_deriv he,C.part_deriv he]
  simp only [polar_moment,spinEval,translationAction,LinearMap.smul_apply,gradedAction_even,
    add_mul,mul_add,mul_smul_comm,smul_mul_assoc]
  module

theorem polar_variation (he : 0 ≤ e) (z : WeylPair) (p : Bool) (v : V) :
    C.part (!p) e (F.rightHook.q z v) =
      bandAct (Z₀.spinBandBar e (conj z)) p (C.part p e v) := by
  have h (i : Fin 2) : C.part (!p) e (F.bar i v) =
      bandAct (Z₀.fields.susy.bandBar Z₀.energy i e) p (C.part p e v) :=
    (C.actions he).bar i v p
  rw [ContinuumSector.spinBandBar,starRingEnd_self_apply,bandAct_spin]
  simp only [PointMultiplet.rightHook,HookFrame.q,spinEval,LinearMap.add_apply,
    LinearMap.smul_apply,map_add,map_smul,h]

theorem column_descent (h : PointScalar F φ) (he : 0 ≤ e) {y z : WeylPair}
    (det : y 0 * z 1 - y 1 * z 0 = 1) (i : Fin 2) :
    bandAct (Z₀.spinBandBar e (conj z)) true (C.full (F.polarA y i y) e) =
      bandTranslate (polar_moment J i y e) (C.full φ e) := by
  rw [C.single (column_odd F i y), C.single h.even,← polar_variation C he,
    h.column det,polar_derivative C he,Bool.not_true]

theorem polar_commute (h : PointScalar F φ) (he : 0 ≤ e) (z : WeylPair) :
    Commute (Z₀.spinBandBar e (conj z)) (C.full φ e) :=
  (spin_commutes _ fun i => (scalar_commutes C h he i).symm).symm

#print axioms XuGap.EnergyUnits.column_odd
#print axioms XuGap.EnergyUnits.polar_derivative
#print axioms XuGap.EnergyUnits.polar_variation
#print axioms XuGap.EnergyUnits.column_descent
#print axioms XuGap.EnergyUnits.polar_commute
end EnergyUnits
end XuGap
