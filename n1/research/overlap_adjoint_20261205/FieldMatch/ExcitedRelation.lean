import PhysicalRelation
import XuGap.OriginBar

/-!
# Both excited-state terms of the local relation

Work on the common smooth domain before compressing. The uniform bound
on the odd point field then gives a norm limit on shrinking bands without
a mass-gap assumption.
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
    {P : Separated I Y} {S : DottedSpin Y Z} {a : I → ℝ → ℂ}

theorem even_polar_test (C : MultipletChart Z₀ F) (v : V) (u : WeylPair) (g : SpaceTest) :
    C.readTest false g (F.rightHook.q (conj u) v) =
      rotatedAction (Z₀.coreBar u) true (C.readTest true g v) := by
  have e (i : Fin 2) : C.readTest false g (F.bar i v) =
      Z₀.fields.susy.dotted i true (C.readTest true g v) := C.readBar g i v true
  simp only [HookFrame.q,PointMultiplet.rightHook,ContinuumSector.coreBar,spinEval,
    LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,e,Superalgebra.dotted,
    rotatedAction,gradedAction_odd,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
  module

theorem even_polar_point (C : MultipletChart Z₀ F) (v : V) (z : WeylPair)
    (i l : J.resolution.smooth) :
    C.partForm i l false (F.rightHook.q z v) = descentPhase *
      (C.partForm (Z₀.coreQ (conj z) i) l true v +
       C.partForm i (Z₀.coreBar (conj z) l) true v) := by
  apply (C.part_value i l false _).eq (((C.part_value (Z₀.coreQ (conj z) i) l true v).plus
    (C.part_value i (Z₀.coreBar (conj z) l) true v)).times descentPhase)
  intro g _
  have e := even_polar_test C v (conj z) g
  rw [starRingEnd_self_apply] at e
  rw [e,rotatedAction,LinearMap.smul_apply,gradedAction_odd,LinearMap.smul_apply,
    LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,inner_smul_right,
    inner_add_right,Z₀.core_pair]

variable (r : ReferenceMean S P fp)

theorem reference_point (w : VacuumMatch C φ one S P a r.one)
    (k : ScalarIdentity F one) (hn : C.normalizedUnit one) (i l : J.resolution.smooth) :
    C.partForm i l false (w.embed (r.Φ.part fp ())) - r.ξ * ⟪i,l⟫_ℂ =
      descentPhase * (C.partForm (Z₀.coreQ (conj w.z) i) l true (w.embed r.v) +
        C.partForm i (Z₀.coreBar (conj w.z) l) true (w.embed r.v)) := by
  have e : C.partForm i l false one = ⟪i,l⟫_ℂ :=
    (C.even_entry k.even i l).symm.trans (C.unit_entry k hn i l)
  rw [← e,← smul_eq_mul,← map_smul,← map_sub,reference_field r w,even_polar_point]

theorem reference_limit (w : VacuumMatch C φ one S P a r.one)
    (k : ScalarIdentity F one) (hn : C.normalizedUnit one) :
    Tendsto (fun d => C.part false d (w.embed (r.Φ.part fp ())) - r.ξ • J.cut d)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let A := Z₀.fields.form (C.label true (w.embed r.v))
  let M := fieldConstant A * 2^fieldDegree A
  have h : Tendsto (fun d : ℝ => 4 * Real.sqrt d * Real.sqrt (spinRay w.z 0) * M)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have c : Continuous (fun d : ℝ => 4 * Real.sqrt d * Real.sqrt (spinRay w.z 0) * M) :=
      by fun_prop
    simpa using c.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  apply squeeze_zero_norm' _ h
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with d hd hu
  have hd' : 0 < d := hd
  have hu' : d < 1 := hu
  refine (reference_cost r w k hn hd').trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (physicalPoint_bound A hd'.le 0).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : 1+d ≤ 2) _) (fieldConstant_nonneg A))

#print axioms XuGap.EnergyUnits.even_polar_test
#print axioms XuGap.EnergyUnits.even_polar_point
#print axioms XuGap.EnergyUnits.reference_point
#print axioms XuGap.EnergyUnits.reference_limit
end EnergyUnits
end XuGap
