import YM.CF.Fock.Glacier
import PhysicalKernel
import MinorReading

/-! # Finite-time boundary and its determinant

The boundary operator can fail to be idempotent. Its complement
has an explicit determinant even when the overlap has zero modes.
-/
namespace Paper.Occupied
open YM.CF YM.CF.Fock Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace
attribute [local instance] opCStarAlgebra
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

def thermalP (H : Op n) (u : ℝ) : Op n :=
  (1/2:ℝ) • (1 + cfc (fun x : ℝ => Real.tanh (u*x/2)) H)

private theorem thermal_scalar (x : ℝ) :
    Real.exp x * Real.exp x * (1-1/2*(1+Real.tanh x)) = 1/2*(1+Real.tanh x) ∧
    (1-1/2*(1+Real.tanh x)) * 2 * Real.cosh x = Real.exp (-x) := by
  have h := (Real.cosh_pos x).ne'
  have a : (1-1/2*(1+Real.tanh x)) * 2 * Real.cosh x = Real.exp (-x) := by
    rw [← Real.cosh_sub_sinh,Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring
  have b : 1/2*(1+Real.tanh x) * 2 * Real.cosh x = Real.exp x := by
    rw [← Real.cosh_add_sinh,Real.tanh_eq_sinh_div_cosh]
    field_simp
  refine ⟨?_,a⟩
  apply mul_right_cancel₀ (show 2 * Real.cosh x ≠ 0 from mul_ne_zero (by norm_num) h)
  rw [mul_assoc (Real.exp x * Real.exp x),← mul_assoc _ 2, a,
    ← mul_assoc _ 2,b,mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

theorem grow_cfc {H : Op n} (hH : H.IsHermitian) (u : ℝ) :
    grow H u = cfc (fun x : ℝ => Real.exp (u*x)) H := by
  rw [hH.cfc_eq]
  have hh : H = spectral hH.eigenvectorUnitary hH.eigenvalues := hH.spectral_theorem
  exact (congrArg (fun M => grow M u) hh).trans (glacial _ _ _)

theorem grow_thermal {H : Op n} (hH : H.IsHermitian) (u : ℝ) :
    grow H (u/2) * grow H (u/2) * (1-thermalP H u) = thermalP H u := by
  rw [grow_cfc hH,thermalP,hH.cfc_eq,hH.cfc_eq]
  let V := hH.eigenvectorUnitary
  let d := hH.eigenvalues
  let a := fun i => Real.exp (u/2 * d i)
  let b := fun i => Real.tanh (u * d i / 2)
  change spectral V a * spectral V a * (1-(1/2:ℝ) • (1+spectral V b)) =
    (1/2:ℝ) • (1+spectral V b)
  rw [← spectral_one V,spectral_add,spectral_smul,spectral_sub,spectral_mul,spectral_mul]
  apply congrArg
  funext i
  simp only [a,b,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  rw [show u/2*d i = u*d i/2 by ring]
  exact (thermal_scalar _).1

private theorem thermal_trace (V : UNI n) (d : n → ℝ) :
    (Matrix.trace (spectral V d)).re = ∑ i, d i := by
  rw [spectral,twist_formula,Matrix.trace_mul_cycle,
    show star V.val * V.val = 1 from V.property.1,one_mul,Matrix.trace_diagonal]
  simp only [Complex.re_sum,Complex.ofReal_re]

theorem thermal_det {H : Op n} (hH : H.IsHermitian) (ht : H.trace = 0) (u : ℝ) :
    ‖(1-thermalP H u).det‖ * 2^(Fintype.card n) *
      Real.exp (Matrix.trace (cfc (fun x : ℝ => Real.log (Real.cosh (u*x/2))) H)).re = 1 := by
  let V := hH.eigenvectorUnitary
  let d := hH.eigenvalues
  have hh : H = spectral V d := hH.spectral_theorem
  have hz : ∑ i, d i = 0 := by rw [← thermal_trace V,← hh,ht,Complex.zero_re]
  let b := fun i => Real.tanh (u*d i/2)
  let r : n → ℝ := 1 - (1/2:ℝ) • (1+b)
  have hp : 1-thermalP H u = spectral V r := by
    rw [thermalP,hH.cfc_eq]
    change 1-(1/2:ℝ) • (1+spectral V b) = _
    rw [← spectral_one V,spectral_add,spectral_smul,spectral_sub]
  have hd : (spectral V r).det = ((∏ i, r i : ℝ) : ℂ) := by
    rw [spectral,twist_formula,Matrix.det_mul,Matrix.det_mul,mul_right_comm,
      ← Matrix.det_mul,show V.val * star V.val = 1 from V.property.2,
      Matrix.det_one,one_mul,Matrix.det_diagonal,Complex.ofReal_prod]
  have htr : (Matrix.trace (cfc (fun x : ℝ => Real.log (Real.cosh (u*x/2))) H)).re =
      ∑ i, Real.log (Real.cosh (u*d i/2)) := by
    rw [hH.cfc_eq]
    exact thermal_trace V (fun i => Real.log (Real.cosh (u*d i/2)))
  have hm : (∏ i, r i) * 2^(Fintype.card n) * Real.exp (∑ i, Real.log (Real.cosh (u*d i/2))) = 1 := by
    have ht2 : (2:ℝ)^Fintype.card n = ∏ _i : n, (2:ℝ) := by simp
    rw [Real.exp_sum,ht2,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    calc
      _ = ∏ i, Real.exp (-(u*d i/2)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Real.exp_log (Real.cosh_pos _)]
        exact (thermal_scalar _).2
      _ = 1 := by
        rw [← Real.exp_sum,Finset.sum_neg_distrib,← Finset.sum_div,← Finset.mul_sum,hz,
          mul_zero,zero_div,neg_zero,Real.exp_zero]
  rw [hp,hd,Complex.norm_real,Real.norm_eq_abs,htr]
  simpa only [abs_mul,abs_pow,abs_of_pos (show (0:ℝ)<2 by norm_num),
    abs_of_pos (Real.exp_pos _),abs_one] using congrArg abs hm

end
end Paper.Occupied


/-! # Vanishing of the Hermitian Wilson trace

For each direction the corresponding gamma matrix commutes with that
Wilson summand and anticommutes with the grading. Cyclicity therefore
kills its graded trace, also when a hopping edge returns to its own site.
-/
namespace Paper.Occupied
open Matrix
variable {N : ℕ+}

private theorem graded_trace_zero (i : Fin 4) (W : FieldOp N)
    (h : Commute (onSpin (gamma i)) W) :
    trace (onSpin gammaFive * W) = 0 := by
  have hsq : onSpin (N:=N) (gamma i) * onSpin (gamma i) = 1 := by
    have h₁ : gamma i * gamma i = 1 := YM.CF.gammaOne i
    rw [spin_mul,h₁,spin_one]
  have hanti : onSpin (N:=N) gammaFive * onSpin (gamma i) =
      -(onSpin (gamma i) * onSpin gammaFive) := by
    have h₅ : gammaFive * gamma i = -(gamma i * gammaFive) := YM.CF.gradingSwap i
    rw [spin_mul,h₅,spin_neg,spin_mul]
  have ha : onSpin gammaFive * W * onSpin (gamma i) =
      -(onSpin (gamma i) * (onSpin gammaFive * W)) := by
    rw [mul_assoc,← h.eq,← mul_assoc,hanti,neg_mul,mul_assoc]
  have he : trace (onSpin gammaFive * W) = -trace (onSpin gammaFive * W) := by
    calc
      _ = trace ((onSpin gammaFive * W * onSpin (gamma i)) * onSpin (gamma i)) := by
        rw [mul_assoc _ (onSpin (gamma i)) (onSpin (gamma i)),hsq,mul_one]
      _ = -trace (onSpin gammaFive * W) := by
        rw [ha,neg_mul,trace_neg,trace_mul_comm,← mul_assoc,hsq,one_mul]
  linear_combination (1/2:ℂ) * he

theorem wilson_trace_zero (cut : Lattice N) (U : GaugeField N) :
    Matrix.trace (hermitianWilson cut U) = 0 := by
  have hc : trace (onSpin gammaFive * (-1 : FieldOp N)) = 0 :=
    graded_trace_zero 0 _ (Commute.one_right _).neg_right
  rw [hermitianWilson,wilson,mul_add,Finset.mul_sum,trace_add,trace_sum,hc,zero_add]
  refine Finset.sum_eq_zero fun i _ => graded_trace_zero i _ ?_
  have hf : Commute (onSpin (gamma i)) (hopping cut U i) :=
    spin_hop cut U (gamma i) i
  have hb : Commute (onSpin (gamma i)) (star (hopping cut U i)) :=
    spin_hop_star cut U (gamma i) i
  exact ((Commute.one_right _).sub_right ((hf.add_right hb).smul_right (1/2:ℝ))).add_right
    ((Commute.refl _).mul_right ((hf.sub_right hb).smul_right (1/2:ℝ)))

end Paper.Occupied
