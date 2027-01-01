import Su2Construction.BoxHop
import Su2Construction.BoxRange

/-! Individual spin and color entries of forward and backward hops.
The identities also hold at a link crossing the displayed boundary. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

open Torus
variable {n k : ℕ} [NeZero n]

variable {d b l : ℕ} [NeZero l] {x y : CoverSite}


theorem box_spin_read (x : CoverSite) (c : Fin 3) (z : Fin 4 → ℂ) (j : Slot n) :
    (∑ s, z s • boxRow n (x,s,c)) j =
      if projectSite n x = j.1 ∧ c = j.2.2 then z j.2.1 * liftSign n x else 0 := by
  obtain ⟨y,a,b⟩ := j
  rw [Finset.sum_apply,Finset.sum_eq_single a]
  · simp [boxRow,Pi.single_apply,projectSlot,eq_comm]
  · intro s _ hs
    simp [boxRow,Pi.single_apply,projectSlot,Ne.symm hs]
  · simp

theorem box_color_read (x : CoverSite) (s : Fin 4) (z : Fin 3 → ℂ) (j : Slot n) :
    (∑ c, z c • boxRow n (x,s,c)) j =
      if j.1 = projectSite n x ∧ s = j.2.1 then z j.2.2 * liftSign n x else 0 := by
  obtain ⟨y,a,b⟩ := j
  rw [Finset.sum_apply,Finset.sum_eq_single b]
  · simp [boxRow,Pi.single_apply,projectSlot,eq_comm]
  · intro c _ hc
    simp [boxRow,Pi.single_apply,projectSlot,Ne.symm hc]
  · simp

theorem box_spin (n : ℕ) [NeZero n] (i : CoverSlot) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    boxRow n i ᵥ* liftSpin M = ∑ s, M i.2.1 s • boxRow n (i.1,s,i.2.2) := by
  funext j
  rw [boxRow,Matrix.single_vecMul,Pi.smul_apply,smul_eq_mul,box_spin_read]
  simp only [liftSpin,projectSlot,mul_ite,mul_zero,zero_mul,mul_comm]

theorem box_forward (i : CoverSlot) (U : Config n) (j : Fin 4) :
    boxRow n i ᵥ* shift U j =
      ∑ c, (adjColor (U (projectSite n i.1,j)) i.2.2 c : ℂ) •
        boxRow n (i.1+coverStep j,i.2.1,c) := by
  funext a
  rw [boxRow,Matrix.single_vecMul,Pi.smul_apply,smul_eq_mul,box_color_read,
    sign_step,project_advance]
  simp only [shift,projectSlot,mul_ite,mul_zero,zero_mul,mul_assoc,mul_left_comm,mul_comm]

theorem box_backward (i : CoverSlot) (U : Config n) (j : Fin 4) :
    boxRow n i ᵥ* star (shift U j) =
      ∑ c, (adjColor (U (projectSite n (i.1-coverStep j),j)) c i.2.2 : ℂ) •
        boxRow n (i.1-coverStep j,i.2.1,c) := by
  funext a
  have he : projectSite n i.1 = advance a.1 j ↔ a.1 = projectSite n (i.1-coverStep j) := by
    rw [project_retreat]
    constructor
    · intro h
      rw [h,Torus.retreat_advance]
    · intro h
      rw [h,Torus.advance_retreat]
  rw [boxRow,Matrix.single_vecMul,Pi.smul_apply,smul_eq_mul,box_color_read,sign_back,
    Matrix.star_apply]
  simp only [shift,projectSlot,he,show a.2.1 = i.2.1 ↔ i.2.1 = a.2.1 from eq_comm]
  split
  · rename_i ha
    rw [ha.1,star_mul']
    have hs (z : Site n) : star (spinSeam z j) = spinSeam z j := by
      unfold spinSeam
      split <;> simp
    rw [hs]
    simp [mul_assoc,mul_left_comm,mul_comm]
  · simp

end XuGap.Su2Construction
end
