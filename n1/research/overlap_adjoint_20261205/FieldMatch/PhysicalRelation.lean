import MagneticReading
import XuGap.PolarCharge
import XuGap.PolarCost
import XuGap.EvenBoost

/-!
# The same local primitive on the physical energy bands

Project the variation to its even component. Only the odd component of
the chosen primitive enters, even when the embedding mixes parities.
The spinor norm is retained at the input normalization.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ one : V} {C : MultipletChart Z₀ F}
    {Y I : Type} [AddCommGroup Y] [Module ℂ Y] {fp : FinitePart}
    {P : Separated I Y} {S : DottedSpin Y Z} {a : I → ℝ → ℂ} {d : ℝ}

theorem even_variation (C : MultipletChart Z₀ F) (hd : 0 ≤ d) (z : WeylPair) (v : V) :
    C.part false d (F.rightHook.q z v) =
      bandAct (Z₀.spinBandBar d (conj z)) true (C.part true d v) := by
  have h (i : Fin 2) : C.part false d (F.bar i v) =
      bandAct (Z₀.fields.susy.bandBar Z₀.energy i d) true (C.part true d v) :=
    (C.actions hd).bar i v true
  rw [ContinuumSector.spinBandBar,starRingEnd_self_apply,bandAct_spin]
  simp only [PointMultiplet.rightHook,HookFrame.q,spinEval,LinearMap.add_apply,
    LinearMap.smul_apply,map_add,map_smul,h]

omit [CompleteSpace H] in
theorem spin_eval_general (z : WeylPair) (v : Fin 2 → H) :
    ‖spinEval z v‖^2 ≤ spinRay z 0 * (‖v 0‖^2 + ‖v 1‖^2) := by
  have h := norm_add_le (z 0 • v 0) (z 1 • v 1)
  rw [norm_smul,norm_smul] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [spinRay_time,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  nlinarith only [sq_nonneg (‖z 0‖*‖v 1‖-‖z 1‖*‖v 0‖)]

theorem dotted_cost (Z₀ : ContinuumSector J L ι) (hd : 0 < d) (z : WeylPair) :
    ‖Z₀.spinBandBar d (conj z)‖ ≤ 2 * Real.sqrt d * Real.sqrt (spinRay z 0) := by
  have hz : 0 ≤ spinRay z 0 := by
    rw [spinRay_time,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    positivity
  rw [ContinuumSector.spinBandBar,starRingEnd_self_apply]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have cost := Z₀.band_cost hd x
  simp only [Fin.sum_univ_two] at cost
  apply le_of_sq_le_sq _ (by positivity)
  refine (spin_eval_general z (fun i => Z₀.fields.susy.bandBar Z₀.energy i d x)).trans ?_
  rw [show (2 * Real.sqrt d * Real.sqrt (spinRay z 0) * ‖x‖)^2 =
      spinRay z 0 * (2 * Real.sqrt d * ‖x‖)^2 by
        rw [mul_comm (2 * Real.sqrt d),mul_assoc,mul_pow,Real.sq_sqrt hz]]
  apply mul_le_mul_of_nonneg_left _ hz
  linarith only [cost,sq_nonneg ‖Z₀.fields.susy.bandQ Z₀.energy 0 d x‖,
    sq_nonneg ‖Z₀.fields.susy.bandQ Z₀.energy 1 d x‖]

variable (r : ReferenceMean S P fp) (w : VacuumMatch C φ one S P a r.one)

theorem reference_field (w : VacuumMatch C φ one S P a r.one) :
    w.embed (r.Φ.part fp ()) - r.ξ • one = F.rightHook.q w.z (w.embed r.v) := by
  have h := congrArg w.embed r.scalar
  rwa [map_sub,map_smul,w.unit,w.charge] at h

theorem reference_band (w : VacuumMatch C φ one S P a r.one)
    (k : ScalarIdentity F one) (hn : C.normalizedUnit one) (hd : 0 ≤ d) :
    C.part false d (w.embed (r.Φ.part fp ())) - r.ξ • J.cut d =
      bandAct (Z₀.spinBandBar d (conj w.z)) true (C.part true d (w.embed r.v)) := by
  rw [← C.unit_band k hn, C.single k.even, ← map_smul, ← map_sub, reference_field r w,
    even_variation C hd]

theorem reference_cost (w : VacuumMatch C φ one S P a r.one)
    (k : ScalarIdentity F one) (hn : C.normalizedUnit one) (hd : 0 < d) :
    ‖C.part false d (w.embed (r.Φ.part fp ())) - r.ξ • J.cut d‖ ≤
      4 * Real.sqrt d * Real.sqrt (spinRay w.z 0) * ‖C.part true d (w.embed r.v)‖ := by
  rw [reference_band r w k hn hd.le]
  refine (rotated_norm _ _ true).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  linarith only [dotted_cost Z₀ hd w.z]

#print axioms XuGap.EnergyUnits.even_variation
#print axioms XuGap.EnergyUnits.spin_eval_general
#print axioms XuGap.EnergyUnits.dotted_cost
#print axioms XuGap.EnergyUnits.reference_field
#print axioms XuGap.EnergyUnits.reference_band
#print axioms XuGap.EnergyUnits.reference_cost
end EnergyUnits
end XuGap
