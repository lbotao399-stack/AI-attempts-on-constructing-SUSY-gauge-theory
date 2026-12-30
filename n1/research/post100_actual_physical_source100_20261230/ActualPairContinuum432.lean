import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
noncomputable section
open scoped BigOperators Matrix
namespace ActualPairContinuum432

abbrev M := Matrix (Fin 4) (Fin 4) ℂ
/-- Exactly the original Pair(9) half-trace polarization. -/
def polar (F G : M) : ℂ :=
  (Matrix.trace F/2)*(Matrix.trace G/2)-Matrix.trace (F*G)/2

/-- Paired diagonal at quaternionic eigenvalues a,b. -/
def pairedDiag (a b : ℝ) : M :=
  Matrix.diagonal (![ (a:ℂ), (a:ℂ), (b:ℂ), (b:ℂ) ])

theorem diagonal_polar_formula (a b : ℝ) (G : M) :
    (polar (pairedDiag a b) G).re =
      (b*((G 0 0).re+(G 1 1).re)+a*((G 2 2).re+(G 3 3).re))/2 := by
  simp [polar,pairedDiag,Matrix.trace,Matrix.diagonal_mul,Fin.sum_univ_succ,
    Complex.sub_re, Complex.mul_re]
  ring

theorem diagonal_polar_floor (a b l r : ℝ) (G : M)
    (hl : 0 ≤ l) (hr : 0 ≤ r)
    (ha : l ≤ a) (hb : l ≤ b)
    (hG : ∀ j, r ≤ (G j j).re) :
    2*l*r ≤ (polar (pairedDiag a b) G).re := by
  rw [diagonal_polar_formula]
  have ha0 := hl.trans ha
  have hb0 := hl.trans hb
  have h₀ : 2*r ≤ (G 0 0).re+(G 1 1).re := by linarith [hG 0,hG 1]
  have h₁ : 2*r ≤ (G 2 2).re+(G 3 3).re := by linarith [hG 2,hG 3]
  have hp := mul_le_mul hb h₀ (by positivity) hb0
  have hq := mul_le_mul ha h₁ (by positivity) ha0
  linarith

theorem trace_conjugate (U A : M) (hU : Uᴴ*U=1) :
    Matrix.trace (U*A*Uᴴ) = Matrix.trace A := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

theorem polar_conjugate (U F G : M) (hU : Uᴴ*U=1) :
    polar (U*F*Uᴴ) (U*G*Uᴴ) = polar F G := by
  have hprod : (U*F*Uᴴ)*(U*G*Uᴴ)=U*(F*G)*Uᴴ := by
    calc
      _ = (U*F)*(Uᴴ*U)*G*Uᴴ := by noncomm_ring
      _ = _ := by rw [hU, Matrix.mul_one]; noncomm_ring
  unfold polar
  rw [hprod,trace_conjugate U F hU,trace_conjugate U G hU,trace_conjugate U (F*G) hU]

/-- One fixed smooth profile pair: the actual positive spectrum in a
paired eigenframe and actual lower bound on the other compression in
that same frame give the signed continuum polarization floor. -/
theorem paired_continuum_floor (F G U G' : M) (a b l r : ℝ)
    (hU : Uᴴ*U=1) (hF : F=U*pairedDiag a b*Uᴴ)
    (hG' : G=U*G'*Uᴴ)
    (hl : 0 ≤ l) (hr : 0 ≤ r)
    (ha : l ≤ a) (hb : l ≤ b) (hG : ∀ j, r ≤ (G' j j).re) :
    2*l*r ≤ (polar F G).re := by
  rw [hF,hG',polar_conjugate U (pairedDiag a b) G' hU]
  exact diagonal_polar_floor a b l r G' hl hr ha hb hG

end ActualPairContinuum432
#print axioms ActualPairContinuum432.diagonal_polar_formula
#print axioms ActualPairContinuum432.diagonal_polar_floor
#print axioms ActualPairContinuum432.trace_conjugate
#print axioms ActualPairContinuum432.polar_conjugate
#print axioms ActualPairContinuum432.paired_continuum_floor

