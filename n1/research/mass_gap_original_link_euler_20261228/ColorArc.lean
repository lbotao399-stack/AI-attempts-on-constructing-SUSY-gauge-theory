import XuGap.MovingCollar
import XuGap.TupleColor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The physical one-link generator

The regulator stores the three i-Pauli matrices. The link generator is
their negative half, so its quadratic trace pairing is −δ/2.
-/

noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {X : Type*} [TopologicalSpace X] {p : ℝ × X}
open scoped Quaternion

def axisQuaternion (a : Fin 3) (t : ℝ) : GaugeSU :=
  ⟨⟨Real.cos (t/2), if a = 2 then -Real.sin (t/2) else 0,
    if a = 1 then -Real.sin (t/2) else 0, if a = 0 then -Real.sin (t/2) else 0⟩, by
    apply unitary.mem_iff.mpr
    rw [Quaternion.star_mul_self,Quaternion.self_mul_star,Quaternion.normSq_def']
    fin_cases a <;> simp [Real.cos_sq_add_sin_sq]⟩

def colorArc (a : Fin 3) (t : ℝ) : SU2 := matrixLink (axisQuaternion a t)

def linkGenerator (a : Fin 3) : Mat2 := (-1/2 : ℂ) • colorBasis a

theorem colorArc_matrix (a : Fin 3) (t : ℝ) :
    fundamental (colorArc a t) =
      (Real.cos (t/2) : ℂ) • (1 : Mat2) - (Real.sin (t/2) : ℂ) • colorBasis a := by
  rw [colorArc,matrixLink_fundamental]
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [spinDoublet,axisQuaternion,colorBasis,Complex.ext_iff,-Complex.ofReal_cos,-Complex.ofReal_sin]

theorem colorArc_zero (a : Fin 3) : colorArc a 0 = 1 := by
  apply ActualSU2HaarU01.mat_injective
  change fundamental (colorArc a 0) = 1
  simp [colorArc_matrix]

theorem colorArc_regular (a : Fin 3) :
    PathC1 (fun z : ℝ × X => fundamental (colorArc a z.1)) p := by
  simp only [colorArc_matrix]
  have ht : PathC1 (fun z : ℝ × X => z.1 / 2) p := by
    simpa only [div_eq_mul_inv] using
      (pathC1_time (p := p)).mul (pathC1_const (2:ℝ)⁻¹)
  exact (((ht.smooth Real.contDiff_cos.contDiffAt).complex).smul (pathC1_const _)).sub
    (((ht.smooth Real.contDiff_sin.contDiffAt).complex).smul (pathC1_const _))

theorem colorArc_tangent (a : Fin 3) :
    HasDerivAt (fun t => fundamental (colorArc a t)) (linkGenerator a) 0 := by
  have ht := (hasDerivAt_id' (0 : ℝ)).div_const (2 : ℝ)
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 ht.cos
  have hs := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 ht.sin
  simpa [colorArc_matrix,Function.comp_def,linkGenerator,neg_div] using
    (hc.smul_const (1 : Mat2)).sub (hs.smul_const (colorBasis a))

theorem linkGenerator_trace (a b : Fin 3) :
    trace (linkGenerator a * linkGenerator b) = if a = b then (-1/2 : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [linkGenerator,colorBasis,trace,Matrix.mul_apply,Fin.sum_univ_two,
      Complex.I_mul_I] <;> ring_nf <;> norm_num [Complex.I_sq]

end XuGap

#print axioms XuGap.colorArc_matrix
#print axioms XuGap.colorArc_zero
#print axioms XuGap.colorArc_regular
#print axioms XuGap.colorArc_tangent
#print axioms XuGap.linkGenerator_trace
