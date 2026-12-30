import SeaTranslations.Reindex
import SeaTranslations.ReflectionSeam
import SeaTranslations.MirrorLinks

/-! The spatial part of a reflection sends one shift to its adjoint and the other three to forward shifts. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTranslations

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
variable {n : ℕ} [NeZero n]
open ActualMicroscopicRowsU01 ActualU1GaugeAdmissionU01

omit [NeZero n] in
theorem block_change {p u v : Equiv.Perm (Site n)} {A B : Site n → FiberM}
    (e : p.trans u = v.trans p) (d : ∀ x, A (p x) = B x) :
    (sites p).actOp (blockShift u A) = blockShift v B := by
  apply BasisMove.act_eq
  change blockShift p (fun _ => (1:FiberM)) * _ = _ * blockShift p (fun _ => (1:FiberM))
  rw [blockShift_mul,blockShift_mul,e]
  simp only [one_mul,mul_one,d]

theorem flip_parallel (μ : Fin 4) (U : Config n) :
    (sites (reversePerm μ)).actOp (shift U μ) = star (shift (mirrored μ U) μ) := by
  rw [shift_block,shift_block,blockShift_star]
  apply block_change
  · ext x : 1
    change advance (reverseSite μ x) μ = reverseSite μ (retreat x μ)
    have a := flip_edge μ (retreat x μ)
    rw [flipEnd,advance_retreat] at a
    exact a
  intro x
  change shiftFiber U μ (reverseSite μ x) =
    star (shiftFiber (mirrored μ U) μ (retreat x μ))
  have p : flipEnd μ (retreat x μ) = reverseSite μ x := by rw [flipEnd,advance_retreat]
  have s := reverse_seam μ (retreat x μ)
  rw [p] at s
  unfold shiftFiber
  rw [along_link,p,adjoint_inverse,star_smul,fiberColor_star,star_star,s]
  simp [spinSeam,apply_ite (starRingEnd ℂ)]

theorem flip_side {μ i : Fin 4} (h : i ≠ μ) (U : Config n) :
    (sites (reversePerm μ)).actOp (shift U i) = shift (mirrored μ U) i := by
  rw [shift_block,shift_block]
  apply block_change
  · exact Equiv.ext (fun x => (reverse_cross h x).symm)
  intro x
  change shiftFiber U i (reverseSite μ x) = _
  rw [shiftFiber,shiftFiber,cross_link h,cross_seam h]

#print axioms XuGap.SeaTranslations.block_change
#print axioms XuGap.SeaTranslations.flip_parallel
#print axioms XuGap.SeaTranslations.flip_side

end XuGap.SeaTranslations
