import SeaIsotropy.OffDiagonal

/-! The complete averaged Hermitian form on deterministic rows, including both Weyl components. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaIsotropy

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {j k : Slot s.reference.geometry.n}

theorem as_sum (s : ActualU1ResidualStage) (f : Row s.reference.geometry.n) :
    (fun _ => f : Family s) = ∑ i, f i • readRow s i := by
  funext U j
  simp [Finset.sum_apply,readRow,unitRow,Matrix.one_apply]

include hs in
theorem scalar_diag (j k : Slot s.reference.geometry.n) :
    balanced s (readRow s j) (readRow s j) = (budget s (readRow s k) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re,diagonal hs (f:=readRow s j) continuous_const,common_price hs j k]
  · have h := congrArg Complex.im (SeaGeometry.swap (s:=s) (readRow s j) (readRow s j))
    rw [Complex.star_def,Complex.conj_im] at h
    rw [Complex.ofReal_im]
    linarith

include hs in
theorem scalar_form (k : Slot s.reference.geometry.n) (f w : Row s.reference.geometry.n) :
    balanced s (fun _ => f) (fun _ => w) =
      (f ⬝ᵥ star w) * (budget s (readRow s k) : ℂ) := by
  have c : ∀ i, Continuous (readRow s i) := fun _ => continuous_const
  rw [as_sum s f,as_sum s w,SeaGeometry.expand hs Finset.univ Finset.univ c c,
    dotProduct,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
    (fun l _ hne => by rw [different_slots hs (Ne.symm hne),mul_zero]),
    scalar_diag hs j k]
  rfl

#print axioms XuGap.SeaIsotropy.as_sum
#print axioms XuGap.SeaIsotropy.scalar_diag
#print axioms XuGap.SeaIsotropy.scalar_form

end XuGap.SeaIsotropy
