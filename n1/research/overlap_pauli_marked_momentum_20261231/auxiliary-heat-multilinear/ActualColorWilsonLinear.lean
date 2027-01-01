import ActualRawColorBilinear
import ActualLinkMarkCost

/-! Uniform linear Wilson response to an arbitrary (not necessarily
unitary) color-link array. The exact jump operator supplies sup-norm
control independent of the number of sites. Fixed spin/chirality
matrices are the actual owner's matrices, not new fields. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Derivative
open Paper Matrix YM.CF YM.CF.Lat
open LocalHeat.Radial
open scoped BigOperators Matrix.Norms.L2Operator Kronecker
attribute [local instance] YM.CF.opCStarAlgebra
variable {N:ℕ+}

def colorHop (cut:Paper.Lattice N) (C:ColorGauge N) (i:Fin 4) : FieldOp N :=
  of fun p q=>if p.1+unitStep i=q.1 then
    (if p.1 i=cut i then -1 else 1)*
      ((1:Matrix (Fin 4) (Fin 4) ℂ) p.2.1 q.2.1*C (p.1,i) p.2.2 q.2.2)
    else 0

theorem colorHop_jump (cut:Paper.Lattice N) (C:ColorGauge N) (i:Fin 4) :
    colorHop cut C i=jump (advance i)
      (fun x=>seam cut x i • ((1:Op SpinIdx) ⊗ₖ C (x,i))) := rfl

theorem rawHopping_color (cut:Paper.Lattice N) (U:RawGauge N) (i:Fin 4) :
    rawHopping cut U i=colorHop cut (colorArrayPolar U U) i := rfl

theorem colorHop_add (cut:Paper.Lattice N) (C D:ColorGauge N) (i:Fin 4) :
    colorHop cut (C+D) i=colorHop cut C i+colorHop cut D i := by
  ext p q
  simp only [colorHop,Matrix.of_apply,Matrix.add_apply,Pi.add_apply,mul_add]
  split <;> simp

theorem colorHop_smul (cut:Paper.Lattice N) (r:ℝ) (C:ColorGauge N) (i:Fin 4) :
    colorHop cut (r•C) i=r•colorHop cut C i := by
  ext p q
  simp only [colorHop,Matrix.of_apply,Pi.smul_apply,Matrix.smul_apply,Complex.real_smul]
  split <;> ring

theorem colorHop_norm (cut:Paper.Lattice N) (C:ColorGauge N) (i:Fin 4) :
    ‖colorHop cut C i‖≤‖C‖ := by
  rw [colorHop_jump]
  apply jump_bound _ _ (norm_nonneg _)
  intro x
  rw [norm_smul,seam_norm,one_mul]
  exact (replicas_bound (X:=SpinIdx) _).trans (norm_le_pi_norm C _)

def colorWilsonTerm (cut:Paper.Lattice N) (C:ColorGauge N) (i:Fin 4) : FieldOp N :=
  -((1/2:ℝ)•(colorHop cut C i+star (colorHop cut C i)))+
    onSpin (gamma i)*((1/2:ℝ)•(colorHop cut C i-star (colorHop cut C i)))

def colorWilsonResponse (cut:Paper.Lattice N) (C:ColorGauge N) : FieldOp N :=
  onSpin gammaFive * ∑ i:Fin 4,colorWilsonTerm cut C i

theorem colorWilsonTerm_add (cut:Paper.Lattice N) (C D:ColorGauge N) (i:Fin 4) :
    colorWilsonTerm cut (C+D) i=colorWilsonTerm cut C i+colorWilsonTerm cut D i := by
  unfold colorWilsonTerm
  rw [colorHop_add,star_add]
  simp only [smul_add,smul_sub,mul_add,mul_sub]
  abel

theorem colorWilsonTerm_smul (cut:Paper.Lattice N) (r:ℝ) (C:ColorGauge N) (i:Fin 4) :
    colorWilsonTerm cut (r•C) i=r•colorWilsonTerm cut C i := by
  unfold colorWilsonTerm
  rw [colorHop_smul,StarModule.star_smul]
  simp only [star_trivial,←smul_add,←smul_sub,smul_smul,mul_smul_comm]
  module

theorem colorWilsonResponse_add (cut:Paper.Lattice N) (C D:ColorGauge N) :
    colorWilsonResponse cut (C+D)=colorWilsonResponse cut C+colorWilsonResponse cut D := by
  unfold colorWilsonResponse
  simp_rw [colorWilsonTerm_add,Finset.sum_add_distrib,mul_add]

theorem colorWilsonResponse_smul (cut:Paper.Lattice N) (r:ℝ) (C:ColorGauge N) :
    colorWilsonResponse cut (r•C)=r•colorWilsonResponse cut C := by
  unfold colorWilsonResponse
  simp_rw [colorWilsonTerm_smul,←Finset.smul_sum,mul_smul_comm]

theorem colorWilsonTerm_norm (cut:Paper.Lattice N) (C:ColorGauge N) (i:Fin 4) :
    ‖colorWilsonTerm cut C i‖≤2*‖C‖ := by
  let D:=colorHop cut C i
  have hD:‖D‖≤‖C‖ := colorHop_norm cut C i
  have h1 : ‖(1/2:ℝ)•(D+star D)‖≤‖C‖ := by
    rw [norm_smul,Real.norm_eq_abs,show |(1/2:ℝ)|=1/2 by norm_num]
    have h:=norm_add_le D (star D)
    rw [norm_star] at h
    linarith
  have h2 : ‖(1/2:ℝ)•(D-star D)‖≤‖C‖ := by
    rw [norm_smul,Real.norm_eq_abs,show |(1/2:ℝ)|=1/2 by norm_num]
    have h:=norm_sub_le D (star D)
    rw [norm_star] at h
    linarith
  unfold colorWilsonTerm
  change ‖-((1/2:ℝ)•(D+star D))+onSpin (gamma i)*((1/2:ℝ)•(D-star D))‖≤_
  apply (norm_add_le ..).trans
  rw [norm_neg]
  have h:=norm_mul_le (onSpin (gamma i)) ((1/2:ℝ)•(D-star D))
  rw [LocalHeat.Mark.spin_norm_gamma cut (fun _=>1),one_mul] at h
  linarith [h.trans h2]

theorem colorWilsonResponse_norm (cut:Paper.Lattice N) (C:ColorGauge N) :
    ‖colorWilsonResponse cut C‖≤8*‖C‖ := by
  unfold colorWilsonResponse
  apply (norm_mul_le ..).trans
  rw [LocalHeat.Mark.spin_norm_chir cut (fun _=>1),one_mul]
  apply (norm_sum_le ..).trans
  calc
    _≤∑ _i:Fin 4,2*‖C‖ := Finset.sum_le_sum fun i _=>colorWilsonTerm_norm cut C i
    _=_ := by simp [nsmul_eq_mul]; ring

def constantH (N:ℕ+) : FieldOp N :=
  onSpin gammaFive * (-1+∑ _i:Fin 4,(1:FieldOp N))

theorem constantH_eq (N:ℕ+) : constantH N=(3:ℝ)•onSpin gammaFive := by
  unfold constantH
  have he : (∑ _i:Fin 4,(1:FieldOp N))=(4:ℝ)•(1:FieldOp N) := by
    ext p q
    simp [Matrix.sum_apply,Matrix.one_apply,nsmul_eq_mul]
  rw [he]
  have hh : -(1:FieldOp N)+(4:ℝ)•(1:FieldOp N)=(3:ℝ)•(1:FieldOp N) := by module
  rw [hh,mul_smul_comm,mul_one]

theorem actual_rawH_decomp (cut:Paper.Lattice N) (U:RawGauge N) :
    rawH cut U=constantH N+colorWilsonResponse cut (colorArrayPolar U U) := by
  unfold rawH colorWilsonResponse constantH
  simp_rw [rawHopping_color]
  have hs : (∑ i:Fin 4,
      ((1-(1/2:ℝ)•(colorHop cut (colorArrayPolar U U) i+star (colorHop cut (colorArrayPolar U U) i)))+
        onSpin (gamma i)*((1/2:ℝ)•(colorHop cut (colorArrayPolar U U) i-star (colorHop cut (colorArrayPolar U U) i)))))=
      (∑ _i:Fin 4,(1:FieldOp N))+(∑ i:Fin 4,colorWilsonTerm cut (colorArrayPolar U U) i) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold colorWilsonTerm
    abel
  rw [hs,←add_assoc,mul_add]

#print axioms colorHop_jump
#print axioms rawHopping_color
#print axioms colorHop_norm
#print axioms colorWilsonResponse_add
#print axioms colorWilsonResponse_smul
#print axioms colorWilsonResponse_norm
#print axioms constantH_eq
#print axioms actual_rawH_decomp
end Step18Aux.LocalHeat.Derivative
