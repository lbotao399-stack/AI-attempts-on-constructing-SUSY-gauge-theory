import ActualStrengthForce432
noncomputable section
open Matrix Paper ActualGaugeScalarJet432 ActualStrengthForce432
namespace ActualOriginalCloverForce432

/-- Literal original ActualFiniteSU2OverlapU01 color basis. -/
def originalColorBasis : Fin 3→Fund :=
 ![!![0,Complex.I;Complex.I,0], !![0,1;-1,0], !![Complex.I,0;0,-Complex.I]]
/-- Literal original ActualMicroscopicRowsU01 physical source generator. -/
def physicalGenerator (a:Fin 3) : Fund := (-1/2:ℂ) • originalColorBasis a

theorem original_basis_pauli (a:Fin 3) : originalColorBasis a=Complex.I • Paper.pauli a := by
 ext i j; fin_cases a <;> fin_cases i <;> fin_cases j <;> norm_num [originalColorBasis,Paper.pauli,Complex.I_mul_I]

theorem original_generator_anti (a:Fin 3) : star (physicalGenerator a)=-physicalGenerator a := by
 unfold physicalGenerator
 rw [original_basis_pauli,star_smul,star_smul,pauli_hermitian]
 simp [smul_smul]

theorem original_trace_reverse (P:SU2) (a:Fin 3) :
 (trace (physicalGenerator a*star P.val)).re = -(trace (physicalGenerator a*P.val)).re := by
 have h:star (trace (physicalGenerator a*P.val))= -trace (physicalGenerator a*star P.val) := by
  rw [←trace_conjTranspose]
  change trace (star (physicalGenerator a*P.val))=_
  rw [star_mul,original_generator_anti,mul_neg,trace_neg,trace_mul_comm]
 have hr:=congrArg Complex.re h
 simp at hr
 linarith

/-- The four actual original rooted leaf values are unitary holonomies.
The original clover and source extraction constants are kept verbatim. -/
def originalClover (P:Fin 4→SU2) : Fund :=
 (1/8:ℂ) • ∑ l:Fin 4,((P l).val-star (P l).val)
def originalCurvature (P:Fin 4→SU2) (a:Fin 3) : ℝ :=
 -2*(trace (physicalGenerator a*originalClover P)).re

theorem actual_original_clover_force_sum (P:Fin 4→SU2) (a:Fin 3) :
 originalCurvature P a= -(1/2:ℝ)*∑ l:Fin 4,(trace (physicalGenerator a*(P l).val)).re := by
 unfold originalCurvature originalClover
 rw [mul_smul_comm,Matrix.mul_sum,trace_smul,trace_sum,smul_eq_mul]
 simp only [mul_sub,trace_sub,Complex.mul_re,Complex.re_sum,Complex.sub_re,original_trace_reverse]
 norm_num
 rw [Finset.sum_add_distrib]
 ring

theorem original_leaf_force_deriv (P:SU2) (a:Fin 3) (f:ℝ→SU2) (hf:Jet f (physicalGenerator a)) :
 HasDerivAt (fun t=>(trace (f t*P).val).re) (trace (physicalGenerator a*P.val)).re 0 := by
 have hd (i j:Fin 2):HasDerivAt (fun t=>(f t*P).val i j) ((physicalGenerator a*P.val) i j) 0:=by
  exact HasDerivAt.fun_sum (u:=Finset.univ) (fun k (_:k∈Finset.univ)=>(hf i k).mul_const (P.val k j))
 have ht:=HasDerivAt.fun_sum (u:=Finset.univ) (fun i (_:i∈Finset.univ)=>hd i i)
 change HasDerivAt (fun t=>trace (f t*P).val) (trace (physicalGenerator a*P.val)) 0 at ht
 simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) ht

/-- For the actual negative first edge, right-turn the stored link by
the inverse generator curve. The rooted holonomy gets the same LEFT turn. -/
theorem original_backward_root_turn (U R g:SU2) : (U*g⁻¹)⁻¹*R=g*(U⁻¹*R) := by
 simp [mul_assoc]

theorem original_backward_leaf_force_deriv (U R:SU2) (a:Fin 3) (f:ℝ→SU2) (hf:Jet f (physicalGenerator a)) :
 HasDerivAt (fun t=>(trace ((U*(f t)⁻¹)⁻¹*R).val).re)
    (trace (physicalGenerator a*(U⁻¹*R).val)).re 0 := by
 simpa only [original_backward_root_turn] using original_leaf_force_deriv (U⁻¹*R) a f hf

#print axioms original_basis_pauli
#print axioms original_generator_anti
#print axioms original_trace_reverse
#print axioms actual_original_clover_force_sum
#print axioms original_leaf_force_deriv
#print axioms original_backward_root_turn
#print axioms original_backward_leaf_force_deriv
end ActualOriginalCloverForce432
