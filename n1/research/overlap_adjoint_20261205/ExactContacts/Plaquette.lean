import ExactContacts.ColorTrace

/-!
# The crossed return as four physical plaquettes

The adjoint character is computed with the fundamental representation of
U01. All four sites of the expression are fixed by the incoming crossed
word. There is no averaging over the lattice or over the gauge fields.
-/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
  XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1BlockShiftU01

namespace ExactContacts

theorem character (u : SU2) :
    Matrix.trace (adMatrix u) = (traceReal (fundamental u) : ℂ) ^ 2 - 1 := by
  have e : traceReal (fundamental u) = 2 * (fundamental u 0 0).re := by
    have d := congrArg (fun A : Mat2 => A 1 1) (fundamental_form u)
    simp [traceReal, Matrix.trace, Fin.sum_univ_two, d, Complex.add_re]
    ring
  apply Complex.ext
  · rw [adjoint_trace_real, e]
    simp [pow_two]
    ring
  · simp [Matrix.trace, adMatrix, Complex.im_sum, pow_two]

theorem color_gram_identity (A B : SU2) :
    Matrix.trace ((adMatrix A - adMatrix B) * star (adMatrix A - adMatrix B)) =
      2 * (4 - (traceReal (fundamental (A * B⁻¹)) : ℂ) ^ 2) := by
  have r : adMatrix A * star (adMatrix B) = adMatrix (A * B⁻¹) := by
    rw [adjoint_mul, adjoint_inverse]
  have s : adMatrix B * star (adMatrix A) = star (adMatrix (A * B⁻¹)) := by
    rw [← r, star_mul, star_star]
  rw [star_sub, sub_mul, mul_sub, mul_sub, adjoint_unitaryR, adjoint_unitaryR, r, s,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one,
    Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, character]
  simp [Fintype.card_fin]
  ring

variable {n : ℕ} [NeZero n]

def face (U : Config n) (x : Site n) (μ ν : Fin 4) : ℝ :=
  4 - traceReal (plaquette U x μ ν) ^ 2

theorem fiber_turn (U : Config n) (x : Site n) {μ ν : Fin 4} (d : μ ≠ ν) :
    shiftFiber U μ x * shiftFiber U ν (advance x μ) -
    shiftFiber U ν x * shiftFiber U μ (advance x ν) =
      (spinSeam x μ * spinSeam x ν) • fiberColor
        (adMatrix (U (x,μ) * U (advance x μ,ν)) - adMatrix (U (x,ν) * U (advance x ν,μ))) := by
  simp only [shiftFiber, seam_other x μ ν d, seam_other x ν μ d.symm,
    smul_mul_assoc, mul_smul_comm, smul_smul, fiberColor_mul, ← adjoint_mul]
  rw [mul_comm (spinSeam x ν) (spinSeam x μ), ← smul_sub, fiberColor_sub]

omit [NeZero n] in
theorem seam_unit (x : Site n) (μ ν : Fin 4) :
    (spinSeam x μ * spinSeam x ν) * star (spinSeam x μ * spinSeam x ν) = 1 := by
  unfold spinSeam
  split_ifs <;> simp

omit [NeZero n] in
theorem block_gram (x : Site n) (α : Fin 4) (π : Equiv.Perm (Site n)) (T : Site n → FiberM) :
    colorGram x α (blockShift π T) =
      ∑ i : Fin 3, (T x * star (T x)) (α,i) (α,i) := by
  rw [colorGram, blockShift_star, blockShift_mul]
  simp [colorTrace, blockShift]

theorem gram_fiber (α : Fin 4) (s : ℂ) (e : s * star s = 1) (A : ColorM) :
    (∑ i : Fin 3, ((s • fiberColor A) * star (s • fiberColor A)) (α,i) (α,i)) =
      Matrix.trace (A * star A) := by
  rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, e, one_smul, fiberColor_star,
    fiberColor_mul]
  simp [fiberColor_block, blockShift, Matrix.trace]

/-- One forward two-path commutator, summed over color. -/
theorem forward_face (U : Config n) (x : Site n) (α : Fin 4)
    {μ ν : Fin 4} (d : μ ≠ ν) :
    colorGram x α (corner U μ ν true true) = 2 * (face U x μ ν : ℂ) := by
  change colorGram x α (shift U μ * shift U ν - shift U ν * shift U μ) = _
  rw [shift_block, shift_block, blockShift_mul, blockShift_mul, advancePerm_comm ν μ,
    blockShift_sub, block_gram]
  change (∑ i : Fin 3, ((_ - _) * star (_ - _) : FiberM) (α,i) (α,i)) = _
  simp only [advancePerm, Equiv.coe_fn_mk]
  rw [fiber_turn U x d, gram_fiber α _ (seam_unit x μ ν), color_gram_identity]
  have p : U (x,μ) * U (advance x μ,ν) * (U (x,ν) * U (advance x ν,μ))⁻¹ =
      plaquetteGroup U x μ ν := by simp [plaquetteGroup, mul_assoc]
  rw [p, plaquette_group_matrix, face, Complex.ofReal_sub, Complex.ofReal_pow]
  norm_num

/-- The four bases adjacent to a site in a coordinate plane. -/
def fourFaces (U : Config n) (x : Site n) (μ ν : Fin 4) : ℝ :=
  face U x μ ν + face U (retreat x ν) μ ν +
    (face U (retreat x μ) μ ν + face U (retreat (retreat x μ) ν) μ ν)

theorem local_loss (hn : 4 ≤ n) (U : Config n) (x : Site n) (α : Fin 4)
    {μ ν : Fin 4} (d : μ ≠ ν) :
    (∑ i : Fin 3, loss U μ ν (x,α,i)) = fourFaces U x μ ν / 16 := by
  have z := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun (i : Fin 3) _ => loss_oriented hn U d (x,α,i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at z
  change (32 : ℂ) * (∑ i : Fin 3, (loss U μ ν (x,α,i) : ℂ)) =
    colorGram x α (corner U μ ν true true) +
    colorGram x α (corner U μ ν true false) +
    (colorGram x α (corner U μ ν false true) +
    colorGram x α (corner U μ ν false false)) at z
  rw [right_trace, left_trace, left_trace, right_trace] at z
  simp only [forward_face U _ _ d] at z
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, fourFaces, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_ofNat]
  linear_combination (norm := ring) z / 32

end ExactContacts
