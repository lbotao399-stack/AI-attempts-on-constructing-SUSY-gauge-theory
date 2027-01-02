import AxialCopies.Axial
import PatchGap.Size

/-! Convert the fundamental chord to the same maximum-row-sum norm used by the differentiated path proof. The only dimensional loss is the two entries of each fundamental row. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
variable {n : ℕ} [NeZero n]
open ActualNativeAxialWitnessGenerator851
variable {δ : ℝ} (U : Config n)

open scoped Matrix.Norms.Operator

theorem row_chord (u : SU2) : ‖fundamental u - 1‖ ≤ 2*chord u := by
  let r : NNReal := ⟨2*chord u,mul_nonneg (by norm_num) (Real.sqrt_nonneg _)⟩
  rw [norm_sub_rev,Matrix.linfty_opNorm_def]
  change _ ≤ (r:ℝ)
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ => NNReal.coe_le_coe.mp ?_)
  rw [NNReal.coe_sum,Fin.sum_univ_two,coe_nnnorm,coe_nnnorm]
  have h (j : Fin 2) : ‖((1:Mat2)-fundamental u) i j‖ ≤ chord u :=
    (matrixEntryL2Bound _ _ _).trans_eq (fundamentalChordNorm u)
  change _ ≤ 2*chord u
  rw [two_mul]
  exact add_le_add (h 0) (h 1)

theorem operator_axial {b : Site n} {R : Finset (Link n)} {B : ℕ} (hn : 1 < n)
    (hl : PhysicalWindows.lifted b R B) (hd : 0 ≤ δ)
    (test : ∀ f ∈ axialPatchCurls b R, chord (face U f.1 f.2.1 f.2.2) ≤ δ) :
    PatchGap.closeOn (PatchGap.gauge (axial U b) U) R (8*(B:ℝ)*δ) := by
  intro e he
  exact (row_chord _).trans ((mul_le_mul_of_nonneg_left (weak_axial U hn hl hd test he)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.row_chord
#print axioms XuGap.AxialCopies.operator_axial
