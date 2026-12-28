import XuGap.ActualU1AdjointAlgebraU01
import XuGap.ActualU1MatrixSpectralU01
import Mathlib.Tactic.Linarith
namespace XuGap.ActualU1AdjointChordU01
noncomputable section
open scoped Matrix Matrix.L2OpNorm
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1MatrixSpectralU01
theorem adjoint_chord_le (u : SU2) :
    ‖adMatrix u-1‖≤3*‖(1:Mat2)-fundamental u‖ := by
  have h := norm_sq_le_trace_star_mul (adMatrix u-1)
  rw [star_sub,star_one,sub_mul,mul_sub,mul_sub,mul_one,one_mul,one_mul,
    adjoint_unitaryL] at h
  simp only [Matrix.trace_sub,Matrix.trace_one,Matrix.trace_conjTranspose,
    Complex.sub_re,Complex.conj_re,Complex.natCast_re,Fintype.card_fin] at h
  rw [Matrix.star_eq_conjTranspose,Matrix.trace_conjTranspose,show (star (Matrix.trace (adMatrix u))).re=(Matrix.trace (adMatrix u)).re from rfl,adjoint_trace_real] at h
  norm_num at h
  have hc := fundamental_chord_sq u
  have ht : traceReal (fundamental u)=2*(fundamental u 0 0).re := by
    have hd := congrArg (fun A:Mat2 => A 1 1) (fundamental_form u)
    simp [traceReal, Matrix.trace,Fin.sum_univ_two,hd,Complex.add_re]
    ring
  rw [ht] at hc
  have hz := XuGap.ActualSU2HaarU01.unitary_entry_norm u.val 0 0
  have hz' := (Complex.abs_re_le_norm (fundamental u 0 0)).trans hz
  have ha : (fundamental u 0 0).re≤1 := (le_abs_self _).trans hz'
  have hb : -(1:ℝ)≤(fundamental u 0 0).re := by
    linarith [neg_abs_le (fundamental u 0 0).re]
  have hs : ‖adMatrix u-1‖^2≤9*‖(1:Mat2)-fundamental u‖^2 := by
    rw [hc]
    nlinarith [sq_nonneg ((fundamental u 0 0).re-1)]
  nlinarith [norm_nonneg (adMatrix u-1),norm_nonneg ((1:Mat2)-fundamental u)]
theorem actual_adjoint_plaquette_admitted {n:ℕ} [NeZero n] (β:ℝ) (U:Config n)
    (h:gaugeDensity β U≠0) (x:Site n) (μ ν:Fin 4) (hμν:μ<ν) :
    ‖adMatrix (plaquetteGroup U x μ ν)-1‖<(1/40:ℝ) := by
  have hb := adjoint_chord_le (plaquetteGroup U x μ ν)
  rw [plaquette_group_matrix] at hb
  have ha := actual_plaquette_admitted β U h x μ ν hμν
  linarith
#print axioms adjoint_chord_le
#print axioms actual_adjoint_plaquette_admitted
end
end XuGap.ActualU1AdjointChordU01
