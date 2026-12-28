import ThetaEdge

/-!
# Joint regularity and differentiation of the concrete edge

Use the L² operator norm for the two by two matrices throughout.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeMagneticNeutralLift947 (perturbPhi perturbPhi_contDiff_two)

def entries : (Fin 2 → Fin 2 → ℂ) ≃L[ℝ] Mat :=
  (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv

theorem smooth_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E → Mat)
    (h : ∀ i j, ContDiff ℝ 2 (fun x => A x i j)) : ContDiff ℝ 2 A := by
  have q : ContDiff ℝ 2 (fun x => fun i j => A x i j) :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => h i j
  exact entries.contDiff.comp q

theorem derivative_entries (A : ℝ → Mat) (B : Mat)
    (h : ∀ i j, HasDerivAt (fun x => A x i j) (B i j) 0) : HasDerivAt A B 0 := by
  have q : HasDerivAt (fun x => fun i j => A x i j) (fun i j => B i j) 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => h i j
  exact entries.hasFDerivAt.comp_hasDerivAt 0 q

theorem smooth_cayley : ContDiff ℝ 2 cayleyMat := by
  have s : ContDiff ℝ 2 (fun z : ℂ => (Complex.normSq z:ℂ)) := by
    simp_rw [←Complex.mul_conj]
    exact contDiff_id.mul Complex.conjCLE.contDiff
  have p : ContDiff ℝ 2 (fun z : ℂ => (1+(Complex.normSq z:ℂ))⁻¹) := by
    apply (contDiff_const.add s).inv
    intro z
    exact_mod_cast (show (1:ℝ)+Complex.normSq z ≠ 0 by
      have := Complex.normSq_nonneg z
      positivity)
  apply smooth_entries
  intro i j
  fin_cases i <;> fin_cases j
  · exact p.mul (contDiff_const.sub s)
  · exact p.mul (contDiff_const.mul contDiff_id)
  · exact p.mul (contDiff_const.mul Complex.conjCLE.contDiff)
  · exact p.mul (contDiff_const.sub s)

theorem smooth_diagonal : ContDiff ℝ 2 diagonalRotation := by
  have h : ContDiff ℝ 2 (fun t : ℝ => Complex.I * (t:ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  apply smooth_entries
  intro i j
  fin_cases i <;> fin_cases j
  · exact h.cexp
  · exact contDiff_const
  · exact contDiff_const
  · exact (show ContDiff ℝ 2 (fun t : ℝ => -Complex.I * (t:ℂ)) from
      contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

theorem smooth_reflection : ContDiff ℝ 2 reflected := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [reflected] <;> fun_prop

theorem smooth_charge (ε : ℝ) (i : Fin 4) :
    ContDiff ℝ 2 (fun p : Vec × ℝ => chargeEntry ε p.2 p.1 i) := by
  have h : ContDiff ℝ 2 (fun p : Vec × ℝ => p.2*ε*e i 0/2) :=
    ((contDiff_snd.mul contDiff_const).mul contDiff_const).div_const _
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h)).mul
    (perturbPhi_contDiff_two.comp (smooth_reflection.comp contDiff_fst))

def matrixEdge (ε : ℝ) (i : Fin 4) (p : Vec × ℝ) : Mat := (edge ε p.2 p.1 i : Mat)

theorem smooth_edge (ε : ℝ) (i : Fin 4) : ContDiff ℝ 2 (matrixEdge ε i) := by
  have h : ContDiff ℝ 2 (fun p : Vec × ℝ => p.2*edgeAngle p.1 i) := by
    unfold edgeAngle
    fun_prop
  exact (smooth_cayley.comp (smooth_charge ε i)).mul (smooth_diagonal.comp h)

theorem matrixEdge_zero (ε : ℝ) (i : Fin 4) (x : Vec) : matrixEdge ε i (x,0) = 1 := by
  simp [matrixEdge,edge_zero]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.smooth_entries
#print axioms XuGap.MagneticGrid.derivative_entries
#print axioms XuGap.MagneticGrid.smooth_cayley
#print axioms XuGap.MagneticGrid.smooth_diagonal
#print axioms XuGap.MagneticGrid.smooth_reflection
#print axioms XuGap.MagneticGrid.smooth_charge
#print axioms XuGap.MagneticGrid.smooth_edge
#print axioms XuGap.MagneticGrid.matrixEdge_zero
