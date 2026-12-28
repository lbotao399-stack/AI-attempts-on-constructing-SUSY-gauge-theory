import CellTaylor

/-!
# First variation of the edge on a moving row

The derivative is the same on a row shifted by t v and on the
original row. The sign and the factor two of the half step are
computed before taking the adjoint action.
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
open XuGap.NativeMagneticNeutralLift947 (perturbPhi perturbColor neutralColor)

theorem cayley_derivative {z : ℝ → ℂ} {b : ℂ} (h : HasDerivAt z b 0) (hz : z 0 = 0) :
    HasDerivAt (fun t => cayleyMat (z t)) !![0,2*b;-2*conj b,0] 0 := by
  have hc : HasDerivAt (fun t => conj (z t)) (conj b) 0 :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 h
  have hn : HasDerivAt (fun t => (Complex.normSq (z t):ℂ)) 0 0 := by
    simpa only [hz,map_zero,mul_zero,zero_mul,add_zero,Complex.mul_conj] using h.mul hc
  have hi : HasDerivAt (fun t => (1+(Complex.normSq (z t):ℂ))⁻¹) 0 0 := by
    simpa [hz,one_div] using (hasDerivAt_const (0:ℝ) (1:ℂ)).div
      (hn.const_add 1) (by simp [hz])
  have hd : HasDerivAt (fun t => 1-(Complex.normSq (z t):ℂ)) 0 0 := by
    simpa using hn.const_sub 1
  apply derivative_entries
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [hz,cayleyMat] using hi.mul hd
  · simpa [hz,cayleyMat] using hi.mul (h.const_mul 2)
  · simpa [hz,cayleyMat] using hi.mul (hc.const_mul (-2))
  · simpa [hz,cayleyMat] using hi.mul hd

theorem rotation_derivative {a : ℝ → ℝ} {b : ℝ} (h : HasDerivAt a b 0) (hz : a 0 = 0) :
    HasDerivAt (fun t => diagonalRotation (a t))
      !![Complex.I*b,0;0,-Complex.I*b] 0 := by
  apply derivative_entries
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [hz,diagonalRotation,Matrix.diagonal] using (h.ofReal_comp.const_mul Complex.I).cexp
  · exact hasDerivAt_const 0 0
  · exact hasDerivAt_const 0 0
  · simpa [hz,diagonalRotation,Matrix.diagonal] using (h.ofReal_comp.const_mul (-Complex.I)).cexp

def velocity (ε : ℝ) (x : Vec) (i : Fin 4) : Mat :=
  !![0,2*chargeEntry ε 1 x i;-2*conj (chargeEntry ε 1 x i),0] +
  !![Complex.I*edgeAngle x i,0;0,-Complex.I*edgeAngle x i]

theorem charge_line (ε : ℝ) (x v : Vec) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => chargeEntry ε t (x+t • v) i) (chargeEntry ε 1 x i) 0 := by
  have c : ContDiff ℝ 2 (fun t : ℝ => chargeEntry ε 1 (x+t • v) i) :=
    (smooth_charge ε i).comp
      (show ContDiff ℝ 2 (fun t : ℝ => (x+t • v,(1:ℝ))) by fun_prop)
  have a := ((hasDerivAt_id (0:ℝ)).ofReal_comp).mul
    ((c.differentiable (by norm_num)) 0).hasDerivAt
  have e : (fun t : ℝ => chargeEntry ε t (x+t • v) i) =
      (fun t : ℝ => (t:ℂ)*chargeEntry ε 1 (x+t • v) i) := by
    funext t
    unfold chargeEntry
    push_cast
    ring
  rw [e]
  simpa using a

theorem angle_line (x v : Vec) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => t*edgeAngle (x+t • v) i) (edgeAngle x i) 0 := by
  have c : Differentiable ℝ (fun t : ℝ => edgeAngle (x+t • v) i) := by
    unfold edgeAngle
    fun_prop
  simpa using (hasDerivAt_id (0:ℝ)).mul (c 0).hasDerivAt

theorem moving_edge (ε : ℝ) (x v : Vec) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => matrixEdge ε i (x+t • v,t)) (velocity ε x i) 0 := by
  have h := cayley_derivative (charge_line ε x v i) (by simp [chargeEntry])
  have b := rotation_derivative (angle_line x v i) (by simp)
  have z : chargeEntry ε 0 x i = 0 := by simp [chargeEntry]
  have h0 : cayleyMat 0 = 1 := congrArg Units.val cayley_zero
  have h' := h.mul b
  simp only [zero_smul,add_zero,z,h0,zero_mul,diagonalRotation_zero,one_mul,mul_one] at h'
  exact h'

theorem velocity_connection (ε : ℝ) (x : Vec) (i : Fin 4) :
    velocity ε x i = -Complex.I •
      (((-edgeAngle x i:ℝ):ℂ) • neutralColor +
        ((ε * e i 0:ℝ):ℂ) • perturbColor (perturbPhi (reflected x))) := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [velocity,chargeEntry,neutralColor,perturbColor,map_ofNat] <;> ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.cayley_derivative
#print axioms XuGap.MagneticGrid.rotation_derivative
#print axioms XuGap.MagneticGrid.charge_line
#print axioms XuGap.MagneticGrid.angle_line
#print axioms XuGap.MagneticGrid.moving_edge
#print axioms XuGap.MagneticGrid.velocity_connection
