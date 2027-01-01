import Su2Construction.Clover

/-! The spinor-index order and all four clover paths enter the same gauge law. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open SeaRoots ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01 ActualU1BlockShiftU01

variable {n : ℕ} (g : Frames n)

theorem frame_action (f : Slot n → ℂ) (x : Site n) (α : Fin 4) (i : Fin 3) :
    (f ᵥ* star (frame g)) (x,α,i) = ∑ j, adMatrix (g x) i j * f (x,α,j) := by
  have h (j : Fin 3) : star (adMatrix (g x) i j) = adMatrix (g x) i j :=
    Complex.conj_ofReal _
  rw [Matrix.vecMul,dotProduct,Fintype.sum_prod_type, Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single α]
    · apply Finset.sum_congr rfl
      intro j _
      change f (x,α,j) * star (frame g (x,α,i) (x,α,j)) = _
      simp only [frame,blockShift,Equiv.refl_apply,if_true,fiberColor,
        Matrix.kroneckerMap_apply,Matrix.one_apply,one_mul,h,mul_comm]
    · intro β _ hb
      simp [Matrix.star_apply,frame,blockShift,fiberColor,Matrix.one_apply,Ne.symm hb]
    · simp
  · intro y _ hy
    simp [Matrix.star_apply,frame,blockShift,hy]
  · simp

variable [NeZero n] (U : Config n)

theorem current_row (x : Site n) (μ α : Fin 4) :
    supercurrentRow (SeaRoots.gauge g U) x μ α =
      supercurrentRow U x μ α ᵥ* star (frame g) := by
  funext i
  rcases i with ⟨y,β,j⟩
  rw [frame_action]
  by_cases h : y = x
  · subst y
    simp only [supercurrentRow,if_true,spin_transport,Finset.sum_mul,smul_mul_assoc,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  · simp [supercurrentRow,h]

theorem trace_row (x : Site n) (α : Fin 4) :
    curvatureTraceRow (SeaRoots.gauge g U) x α =
      curvatureTraceRow U x α ᵥ* star (frame g) := by
  funext i
  rcases i with ⟨y,β,j⟩
  rw [frame_action]
  by_cases h : y = x
  · subst y
    simp only [curvatureTraceRow,if_true,spin_transport,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul]
  · simp [curvatureTraceRow,h]

theorem row_algebra (f v : Config n → Slot n → ℂ) (c : Config n → ℂ)
    (hf : f (SeaRoots.gauge g U) = f U ᵥ* star (frame g))
    (hv : v (SeaRoots.gauge g U) = v U ᵥ* star (frame g))
    (hc : c (SeaRoots.gauge g U) = c U) :
    c (SeaRoots.gauge g U) • f (SeaRoots.gauge g U) + v (SeaRoots.gauge g U) =
      (c U • f U + v U) ᵥ* star (frame g) := by
  rw [hf,hv,hc,Matrix.add_vecMul,Matrix.vecMul_smul]

end XuGap.Su2Construction
end
