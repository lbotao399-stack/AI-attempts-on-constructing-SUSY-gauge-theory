import D4Bridge.FixedShell
import XuGap.ActualEndpoint

/-! An endpoint at the moving outer separation uses its unit-band
local approximation. The power of the energy gives the extra radius
decay after the relative transfer is fixed. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} {x : Spatial} {u z : WeylPair} {f b s : V}
    {χ : CompactTransfer} {R : ℝ} {v : ℂ} {w : Momentum}

theorem endpoint_profile {r : ℝ} {D : GapScale → ℝ → H →L[ℂ] H}
    {W : ℝ → ℝ → H →L[ℂ] H} {y : Momentum}
    (a : UniformSlice Z r true D) (p : TransferPatch χ y R)
    (h : ∀ e : GapScale, D e 1 = (↑(((e:ℝ)⁻¹)^((9:ℝ)/2)) : ℂ) • W (e:ℝ)⁻¹ e) :
    (fun c δ => Z.shell.bandRead χ.test c δ (W c⁻¹ c)) ∈ fixedRadius H (7/2) (5/2) := by
  obtain ⟨K,hk⟩ := a.terminal (3/2)
  have m := far_shell_bound (F := fun c => sliceTranslate J (scaleOf c) (D (scaleOf c)) 1)
    (A := fun c δ => Z.shell.bandRead χ.test c δ (W c⁻¹ c)) (S:=1)
    p (fun E _ _ => Classical.choice (hk (scaleOf E)))
  obtain ⟨B,hB,l⟩ := m (by
    intro E he hu δ _ _
    rw [Z.slice_terminal,h,map_smul,scaleOf_val he hu,Real.exp_log (inv_pos.mpr he)])
  exact fixed_far hB l

theorem fixed_outerW (hx : x ≠ 0) (hf : LowComponent C false f 2)
    (ha : LowComponent C true (F.rayCurrent u) (5/2))
    (p : TransferPatch χ (spinRay u) R) :
    C.outerW χ x f u ∈ fixedRadius H (7/2) (5/2) := by
  apply endpoint_profile (W := C.lineW x f (F.rayCurrent u))
    (MultipletChart.uniformW hx hf ha) p
  intro e
  simp only [magnify,one_mul]

#print axioms XuGap.NativeSchwartz.endpoint_profile
#print axioms XuGap.NativeSchwartz.fixed_outerW
end XuGap.NativeSchwartz
