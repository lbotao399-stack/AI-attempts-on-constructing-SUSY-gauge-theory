import ActualRawGroupedSmooth
import ActualSU2MarkArc

/-! Polarize the exact physical hard-two fundamental transporter
and the actual adjoint matrix polynomial in real matrix coordinates.
Uniform norm bounds use the sup norm of the link array and only
FIXED 2×2 / 3×3 matrix costs. No compactness of growing lattice space. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Derivative
open Paper Matrix Complex YM.CF
open Step18Aux.LocalHeat.Radial
open Step18Aux.LocalHeat.Mark (fineFirst)
open scoped BigOperators Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
variable {N:ℕ+}

abbrev RawFine (N:ℕ+) := RawGauge (N*2)
abbrev ColorGauge (N:ℕ+) := Paper.Lattice N×Fin 4 → Matrix (Fin 3) (Fin 3) ℂ

/-- Polarize the original two consecutive fine transporters. -/
def finePolar (U V:RawFine N) : RawGauge N :=
  fun e=>U (fineFirst e)*V (fineSecond e)

theorem finePolar_exact (U:GaugeField (N*2)) :
    finePolar (embedRaw U) (embedRaw U)=embedRaw (fermionLinks U) := rfl

theorem finePolar_add_left (U V W:RawFine N) :
    finePolar (U+V) W=finePolar U W+finePolar V W := by
  funext e; simp [finePolar,add_mul]

theorem finePolar_add_right (U V W:RawFine N) :
    finePolar U (V+W)=finePolar U V+finePolar U W := by
  funext e; simp [finePolar,mul_add]

theorem finePolar_smul_left (r:ℝ) (U V:RawFine N) :
    finePolar (r•U) V=r•finePolar U V := by
  funext e; simp [finePolar]

theorem finePolar_smul_right (r:ℝ) (U V:RawFine N) :
    finePolar U (r•V)=r•finePolar U V := by
  funext e; simp [finePolar]

theorem finePolar_norm (U V:RawFine N) : ‖finePolar U V‖≤‖U‖*‖V‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro e
  exact (norm_mul_le ..).trans (mul_le_mul (norm_le_pi_norm U _) (norm_le_pi_norm V _)
    (norm_nonneg _) (norm_nonneg _))

/-- The owner's actual adjoint trace polynomial, polarized over ℝ.
Star on the second input is real-linear, not complex-linear. -/
def colorPolar (g h:Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  of fun a b=>(1/2)*trace (pauli a*(g*pauli b*star h))

theorem colorPolar_exact (g:Matrix (Fin 2) (Fin 2) ℂ) : colorPolar g g=rawAdjoint g := rfl

theorem colorPolar_add_left (g h z:Matrix (Fin 2) (Fin 2) ℂ) :
    colorPolar (g+h) z=colorPolar g z+colorPolar h z := by
  ext a b
  simp [colorPolar,add_mul,mul_add,trace_add]

theorem colorPolar_add_right (g h z:Matrix (Fin 2) (Fin 2) ℂ) :
    colorPolar g (h+z)=colorPolar g h+colorPolar g z := by
  ext a b
  simp [colorPolar,star_add,mul_add,trace_add]

theorem colorPolar_smul_left (r:ℝ) (g h:Matrix (Fin 2) (Fin 2) ℂ) :
    colorPolar (r•g) h=r•colorPolar g h := by
  ext a b
  simp [colorPolar,trace_smul,Complex.real_smul]
  ring

theorem colorPolar_smul_right (r:ℝ) (g h:Matrix (Fin 2) (Fin 2) ℂ) :
    colorPolar g (r•h)=r•colorPolar g h := by
  ext a b
  simp [colorPolar,StarModule.star_smul,trace_smul,Complex.real_smul]
  ring

theorem pauli_norm_one (a:Fin 3) : ‖pauli a‖=1 := by
  have h := CStarRing.norm_star_mul_self (x:=pauli a)
  rw [LocalHeat.Arc.pauli_self a,LocalHeat.Arc.pauli_square a,norm_one] at h
  nlinarith [norm_nonneg (pauli a)]

theorem fundamental_trace_norm (A:Matrix (Fin 2) (Fin 2) ℂ) : ‖trace A‖≤2*‖A‖ := by
  unfold trace
  apply (norm_sum_le ..).trans
  calc
    _≤∑ i:Fin 2,‖A‖ := Finset.sum_le_sum fun i _=>norm_entry _ _ _
    _=_ := by simp [nsmul_eq_mul]

theorem colorPolar_entry_bound (g h:Matrix (Fin 2) (Fin 2) ℂ) (a b:Fin 3) :
    ‖colorPolar g h a b‖≤‖g‖*‖h‖ := by
  unfold colorPolar
  simp only [Matrix.of_apply,norm_mul]
  have hmat : ‖pauli a*(g*pauli b*star h)‖≤‖g‖*‖h‖ := by
    apply (norm_mul_le ..).trans
    rw [pauli_norm_one,one_mul]
    apply (norm_mul_le ..).trans
    rw [norm_star]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_mul_le ..).trans (by rw [pauli_norm_one,mul_one])
  have hh := (fundamental_trace_norm (pauli a*(g*pauli b*star h))).trans
    (mul_le_mul_of_nonneg_left hmat (by norm_num))
  rw [norm_div,norm_one,show ‖(2:ℂ)‖=2 by norm_num]
  linarith

/-- One fixed 3×3 coordinate assembly cost, never a lattice-cardinality
factor. It could be sharpened to 9; finiteness is sufficient here. -/
def colorCoordinateCost : ℝ :=
  ∑ a:Fin 3,∑ b:Fin 3,‖Matrix.single a b (1:ℂ)‖

theorem colorCoordinateCost_nonneg : 0≤colorCoordinateCost := by
  unfold colorCoordinateCost; positivity

theorem colorPolar_norm (g h:Matrix (Fin 2) (Fin 2) ℂ) :
    ‖colorPolar g h‖≤colorCoordinateCost*‖g‖*‖h‖ := by
  have he : colorPolar g h=∑ a,∑ b,colorPolar g h a b • Matrix.single a b (1:ℂ) := by
    conv_lhs => rw [matrix_eq_sum_single (colorPolar g h)]
    simp
  have hh : 0≤‖g‖*‖h‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    _=‖∑ a,∑ b,colorPolar g h a b • Matrix.single a b (1:ℂ)‖ := congrArg norm he
    _≤∑ a:Fin 3,∑ b:Fin 3,‖colorPolar g h a b • Matrix.single a b (1:ℂ)‖ :=
      (norm_sum_le ..).trans (Finset.sum_le_sum fun a _=>norm_sum_le _ _)
    _≤∑ a:Fin 3,∑ b:Fin 3,(‖g‖*‖h‖)*‖Matrix.single a b (1:ℂ)‖ := by
      apply Finset.sum_le_sum; intro a _
      apply Finset.sum_le_sum; intro b _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (colorPolar_entry_bound g h a b) (norm_nonneg _)
    _=(‖g‖*‖h‖)*colorCoordinateCost := by unfold colorCoordinateCost; simp_rw [Finset.mul_sum]
    _=_ := by ring

def colorArrayPolar (U V:RawGauge N) : ColorGauge N :=
  fun e=>colorPolar (U e) (V e)

theorem colorArrayPolar_add_left (U V W:RawGauge N) :
    colorArrayPolar (U+V) W=colorArrayPolar U W+colorArrayPolar V W := by
  funext e; exact colorPolar_add_left (U e) (V e) (W e)

theorem colorArrayPolar_add_right (U V W:RawGauge N) :
    colorArrayPolar U (V+W)=colorArrayPolar U V+colorArrayPolar U W := by
  funext e; exact colorPolar_add_right (U e) (V e) (W e)

theorem colorArrayPolar_smul_left (r:ℝ) (U V:RawGauge N) :
    colorArrayPolar (r•U) V=r•colorArrayPolar U V := by
  funext e; exact colorPolar_smul_left r (U e) (V e)

theorem colorArrayPolar_smul_right (r:ℝ) (U V:RawGauge N) :
    colorArrayPolar U (r•V)=r•colorArrayPolar U V := by
  funext e; exact colorPolar_smul_right r (U e) (V e)

theorem colorArrayPolar_norm (U V:RawGauge N) :
    ‖colorArrayPolar U V‖≤colorCoordinateCost*‖U‖*‖V‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg colorCoordinateCost_nonneg (norm_nonneg _)) (norm_nonneg _))).mpr
  intro e
  apply (colorPolar_norm (U e) (V e)).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_le_pi_norm U _) colorCoordinateCost_nonneg)
    (norm_le_pi_norm V _) (norm_nonneg _) (mul_nonneg colorCoordinateCost_nonneg (norm_nonneg _))

#print axioms finePolar_exact
#print axioms finePolar_norm
#print axioms colorPolar_exact
#print axioms colorPolar_smul_right
#print axioms pauli_norm_one
#print axioms colorPolar_entry_bound
#print axioms colorPolar_norm
#print axioms colorArrayPolar_norm
end Step18Aux.LocalHeat.Derivative
