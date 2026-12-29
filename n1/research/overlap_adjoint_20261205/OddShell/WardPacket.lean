import OddShell.PaddedConjugate
import XuGap.OddCurlFromCircles

/-! Return the two original all-order shell bounds and apply the original E4 receiver to these very bounds. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F)
variable (i : TripleIndex → ι)
variable [MeasurableSpace Λ] [IsTopologicalGroup Λ] [BorelSpace Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R) (Q : NativeE4SourcePacket C i)
    (norm : ActualNormalizedChart C 2 Q.E1.dagger)
    (T : CapLift Z.action) {v : ℂ} (hv : v ≠ 0) (a : PhysicalCircles C v)


include P norm T hv a in
theorem NativeE4SourcePacket.ward_gap :
    (∀ z : WeylPair, OriginalE4OddShellBound851 C (F.rightHook.currentCurl z) ∧
      OriginalE4OddShellBound851 C (F.leftHook.currentCurl z)) ∧
    OriginalD6PointDecay Z i ∧
    ∃ d : ℝ, 0 < d ∧ Z.fields.susy.P 0 Z.fields.vacuum = 0 ∧
      (∀ j, Z.fields.susy.Q j Z.fields.vacuum = 0 ∧ Z.fields.susy.bar j Z.fields.vacuum = 0) ∧
      J.HP d = 0 ∧
      (∀ v : H, J.cut d v = ⟪(Z.fields.vacuum : H),v⟫_ℂ • (Z.fields.vacuum : H)) ∧
      LinearMap.range (J.cut d).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ d^2 ≤ p.1^2 - ‖p.2‖^2) := by
  have h := odd_curl_decay C B R.current T norm.real hv Q.ward a
  have raw : (∀ z : WeylPair, OriginalE4OddShellBound851 C (F.rightHook.currentCurl z) ∧
      OriginalE4OddShellBound851 C (F.leftHook.currentCurl z)) :=
    fun z => ⟨padded_physical_pair C (F.right_odd z) (h z).1,
      padded_physical_pair C (F.left_odd z) (h z).2⟩
  obtain ⟨d,hd,hp,hr,hm⟩ := Q.terminal C i P norm T hv a
    (fun z => (raw z).1) (fun z => (raw z).2)
  refine ⟨raw,nativeE4OddToDirectPoint C i Q.E1 (fun z => (h z).1) (fun z => (h z).2),
    d,hd,Z.ground_energy,Z.vacuum_susy,hp,?_,hr,?_⟩
  · intro v
    rw [J.cut_kernel hd.le v (by rw [hp]; rfl),
      J.vacuum_projection _ Z.fields.normalized Z.ground Z.unique]
  intro p h
  exact (hm p h).imp_right fun m => ⟨(norm_nonneg _).trans (J.support_future p h),m⟩

#print axioms XuGap.NativeSchwartz.NativeE4SourcePacket.ward_gap
end XuGap.NativeSchwartz
