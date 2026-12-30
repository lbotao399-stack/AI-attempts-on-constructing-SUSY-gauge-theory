import OriginalActualNativeCurvatureChord851
import Mathlib.Tactic

/-! Literal SU2 adjoint transport difference price. The native fundamental
chord is exactly its operator norm displacement. Each actual adjoint
color entry changes by at most twice that chord, before any path
coefficient absolute summation. -/
namespace XuGap.ActualNativeAdjointPathLipschitz851
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01 ActualNativeCurvatureChord851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section

theorem matrixEntryL2Bound {m n:Type}[Fintype m][Fintype n][DecidableEq n](A:Matrix m n ℂ)(i:m)(j:n):‖A i j‖≤‖A‖:=by
  let x:=EuclideanSpace.single j (1:ℂ)
  have h:=Matrix.l2_opNorm_mulVec A x
  have h' := PiLp.norm_apply_le ((EuclideanSpace.equiv m ℂ).symm (A *ᵥ x)) i
  have hx:‖x‖=1:=by simp [x]
  rw [hx,mul_one] at h
  have hv : ((EuclideanSpace.equiv m ℂ).symm (A *ᵥ x)) i=A i j:=by
    change (A *ᵥ (x: n→ℂ)) i=A i j
    change (A *ᵥ Pi.single j 1) i=A i j
    rw [Matrix.mulVec_single_one]
    rfl
  rw [hv] at h'
  exact h'.trans h

theorem fundamentalChordNorm (u:SU2):‖(1:Mat2)-fundamental u‖=chord u:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [fundamental_chord_sq]
  change 2-traceReal (fundamental u)=(Real.sqrt (2-traceReal (fundamental u)))^2
  rw [Real.sq_sqrt (sub_nonneg.mpr (fundamental_trace_le u))]

theorem fundamentalRelativeNorm (u v:SU2):‖fundamental u-fundamental v‖≤chord (u*v⁻¹):=by
  have he : fundamental u-fundamental v=(fundamental (u*v⁻¹)-1)*fundamental v:=by
    rw [sub_mul,one_mul,←fund_mul,mul_assoc,inv_mul_cancel,mul_one]
  rw [he]
  refine (norm_mul_le _ _).trans ?_
  rw [fund_norm_one,mul_one,←norm_sub_rev,fundamentalChordNorm]

theorem physicalColorBasisNorm (a:Fin 3):‖colorBasis a‖=1:=by
  have h:=Matrix.l2_opNorm_conjTranspose_mul_self (colorBasis a)
  have hu : (colorBasis a)ᴴ*colorBasis a=1:=by
    fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,Matrix.one_apply,colorBasis,show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl]
  rw [hu,norm_one] at h
  nlinarith [norm_nonneg (colorBasis a)]

theorem traceRealNorm (A:Mat2): |traceReal A|≤2*‖A‖:=by
  unfold traceReal Matrix.trace
  rw [Fin.sum_univ_two,Complex.add_re]
  calc
    _ ≤ |(A 0 0).re|+|(A 1 1).re| := abs_add_le ..
    _ ≤ ‖A 0 0‖+‖A 1 1‖ := add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
    _ ≤ 2*‖A‖ := by linarith [matrixEntryL2Bound A 0 0,matrixEntryL2Bound A 1 1]

theorem actualAdjointEntryChord (u v:SU2)(a b:Fin 3):
    ‖adMatrix u a b-adMatrix v a b‖≤2*chord (u*v⁻¹):=by
  let U:=fundamental u; let V:=fundamental v
  let A:=colorBasis a; let B:=colorBasis b
  have hUA:‖U‖=1:=fund_norm_one u
  have hVA:‖V‖=1:=fund_norm_one v
  have hA:‖A‖=1:=physicalColorBasisNorm a
  have hB:‖B‖=1:=physicalColorBasisNorm b
  have hstar:‖star U-star V‖=‖U-V‖:=by rw [←star_sub]; exact Matrix.l2_opNorm_conjTranspose _
  have hu:‖star U‖=1:=by rw [show ‖star U‖=‖U‖ from Matrix.l2_opNorm_conjTranspose U,hUA]
  have h1:‖A*(U-V)*B*star U‖≤‖U-V‖:=by
    calc
      _ ≤ ‖A*(U-V)*B‖*‖star U‖ := norm_mul_le ..
      _ = ‖A*(U-V)*B‖ := by rw [hu,mul_one]
      _ ≤ ‖A*(U-V)‖*‖B‖ := norm_mul_le ..
      _ = ‖A*(U-V)‖ := by rw [hB,mul_one]
      _ ≤ ‖A‖*‖U-V‖ := norm_mul_le ..
      _ = ‖U-V‖ := by rw [hA,one_mul]
  have h2:‖A*V*B*(star U-star V)‖≤‖U-V‖:=by
    have hAVB:‖A*V*B‖≤1:=by
      calc
        _≤‖A*V‖*‖B‖:=norm_mul_le ..
        _=‖A*V‖:=by rw [hB,mul_one]
        _≤‖A‖*‖V‖:=norm_mul_le ..
        _=1:=by rw [hA,hVA,mul_one]
    exact (norm_mul_le _ _).trans (by rw [hstar]; simpa using mul_le_mul_of_nonneg_right hAVB (norm_nonneg (U-V)))
  have he:A*U*B*star U-A*V*B*star V=A*(U-V)*B*star U+A*V*B*(star U-star V):=by noncomm_ring
  have hn:‖A*U*B*star U-A*V*B*star V‖≤2*‖U-V‖:=by
    rw [he]; exact (norm_add_le _ _).trans (by linarith [h1,h2])
  have htr:traceReal (A*U*B*star U-A*V*B*star V)=traceReal (A*U*B*star U)-traceReal (A*V*B*star V):=by simp [traceReal,Matrix.trace_sub,Complex.sub_re]
  have hread:‖adMatrix u a b-adMatrix v a b‖=(1/2:ℝ)*|traceReal (A*U*B*star U-A*V*B*star V)|:=by
    rw [htr]
    change ‖((-(1/2:ℝ)*traceReal (A*U*B*star U):ℝ):ℂ)-((-(1/2:ℝ)*traceReal (A*V*B*star V):ℝ):ℂ)‖=_
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,←mul_sub,abs_mul]
    norm_num
  rw [hread]
  have hb:=traceRealNorm (A*U*B*star U-A*V*B*star V)
  have hc:=fundamentalRelativeNorm u v
  change ‖U-V‖≤chord (u*v⁻¹) at hc
  linarith

end
end XuGap.ActualNativeAdjointPathLipschitz851
#print axioms XuGap.ActualNativeAdjointPathLipschitz851.fundamentalRelativeNorm
#print axioms XuGap.ActualNativeAdjointPathLipschitz851.actualAdjointEntryChord
