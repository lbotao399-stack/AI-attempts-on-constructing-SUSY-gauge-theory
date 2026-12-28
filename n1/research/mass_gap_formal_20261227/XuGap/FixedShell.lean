import XuGap.FixedRead
import XuGap.ChartGradient

/-!
# The weight-two contribution at unit separation

The angle used to rotate the field stays fixed while the energy
varies. The time smears and the pair of odd variations have
already been taken in the same vacuum sector.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Ω : H} {e : GapScale}
    {D B A : ℝ → H →L[ℂ] H} {m k n : ℕ} {C K L : ℝ}
    {f : TimeTest} {p : Bool} {r : ℝ}
    {h : SliceGrowth D m C} {g : SliceGrowth B k K} {a : SliceGrowth A n L}
variable {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {Z : ContinuumSector J Λ ι}
variable {u v : WeylPair} {R j : ℝ} (T : SpinFrame Z u v)
    (P : CapLift Z.action)
variable {χ : CompactTransfer} {s S : ℝ}

theorem ContinuumSector.unit_read (Z : ContinuumSector J Λ ι)
    (D : ℝ → H →L[ℂ] H) (c : ℝ) (hc : 0 < c) :
    sliceTranslate J physicalUnit D c = fun x => Z.shell.shift c x (D c) := by
  funext x
  rw [Z.shift_act,max_eq_left hc.le]
  simp only [sliceTranslate,physicalUnit,JointSpectrum.moving,mul_one,inv_one,one_smul]

include P in
theorem SpinFrame.fixed_shell (d : InnerSupport Z physicalUnit r u D)
    (b : InnerSupport Z physicalUnit R v B)
    (rot : ∀ E : GapScale, SliceTurn Z.action (T.boost E).g physicalUnit
      (boostFactor E 2) D B)
    (a : TransferPatch χ (spinRay u) s) :
    ShellEstimate J.interior (Z.fields.vacuum : H) S 3 (1/2) (Z.shell.read χ.test D) := by
  obtain ⟨_,⟨k⟩⟩ := T.fixed P d b rot
  have h := k.shell a S
  rw [show (fun c : ℝ => J.interior (c*physicalUnit)) = J.interior
      by funext c; simp [physicalUnit],show (2:ℝ)+1=3 by norm_num] at h
  apply h.congr
  intro c hc _ δ _ _
  rw [Z.unit_read D c hc]
  rfl

#print axioms XuGap.ContinuumSector.unit_read
#print axioms XuGap.SpinFrame.fixed_shell

end XuGap
