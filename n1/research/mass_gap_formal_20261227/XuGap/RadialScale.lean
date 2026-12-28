import XuGap.EvenWeight
import XuGap.ReadScale
import XuGap.RadialPower

/-!
# Returning the weight-two field to physical energy

Use the same external states in physical units and in units
of the separation, including for the strict timelike estimate.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {X} {r R j : ℝ} {m : ℕ}
    {D F Y : GapScale → ℝ → H →L[ℂ] H} {u : WeylPair}
open Real
variable {χ : CompactTransfer} {s : ℝ}
  {M : ℝ → ℝ → H →L[ℂ] H}

theorem scaleOf_radius {t : ℝ} (ht : 0 ≤ t) :
    (scaleOf (exp t)⁻¹ : ℝ) = (exp t)⁻¹ :=
  scaleOf_val (inv_pos.mpr (exp_pos t))
    ((inv_le_one₀ (exp_pos t)).mpr (one_le_exp_iff.mpr ht))

def radialTranslate (S : JointSpectrum H) (D : GapScale → ℝ → H →L[ℂ] H) (t : ℝ) :=
  sliceTranslate S (scaleOf (exp t)⁻¹) (D (scaleOf (exp t)⁻¹))

theorem EvenWeight.radial_family (d : EvenWeight X 2 u D) (T : CapLift X.action)
    (hu : spinRay u 0 = 1) :
    ∃ K, ∀ t : ℝ, 0 < t → Nonempty (EvenShellFamily (fun b => S.interior (b/exp t))
      (X.fields.vacuum : H) 2 K (spinRay u) (radialTranslate S D t)) := by
  obtain ⟨K,h⟩ := d.family T hu
  refine ⟨K,fun t ht => ?_⟩
  have hp : (fun b => S.interior (b/exp t)) =
      (fun b => S.interior (b*(scaleOf (exp t)⁻¹ : ℝ))) := by
    funext b
    rw [scaleOf_radius ht.le,div_eq_mul_inv]
  rw [hp]
  exact h _

theorem ContinuumSector.radial_read (X : ContinuumSector S L ι)
    (χ : CompactTransfer) (D : GapScale → ℝ → H →L[ℂ] H)
    {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (δ : ℝ) :
    shellRead χ.test (δ*(exp t*c)) (radialTranslate S D t (exp t*c)) =
      X.shell.bandRead χ.test c δ (D (scaleOf (exp t)⁻¹) (exp t*c)) := by
  rw [radialTranslate,X.slice_band_read _ _ _ (mul_pos (exp_pos t) hc).le,
    scaleOf_radius ht.le,mul_comm (exp t) c,mul_assoc,mul_inv_cancel₀ (exp_pos t).ne',mul_one]

#print axioms XuGap.scaleOf_radius
#print axioms XuGap.EvenWeight.radial_family
#print axioms XuGap.ContinuumSector.radial_read

end XuGap
