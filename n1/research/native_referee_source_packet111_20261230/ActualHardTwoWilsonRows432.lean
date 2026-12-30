import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Paper.Symmetry
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
noncomputable section
namespace ActualHardTwoSpinLiteral432
open Matrix Complex Paper
open scoped Kronecker
abbrev Spin := Matrix (Fin 4) (Fin 4) ℂ
abbrev Color := Matrix (Fin 3) (Fin 3) ℂ
def parity (k : Bool) : ℂ := if k then -1 else 1
def projector (a : Fin 4) (k : Bool) : Spin := (1/2:ℂ) • (1+parity k • gamma a)
def rotateSpin (a : Fin 4) : Spin := -(gamma a*gammaFive)
def hop (a : Fin 4) (k : Bool) : Spin := -(gammaFive*projector a k)


theorem gamma_star (a : Fin 4) : star (gamma a)=gamma a :=
  (YM.CF.gammaAdj a).star_eq

theorem gamma_sq (a : Fin 4) : gamma a*gamma a=1 := YM.CF.gammaOne a
theorem grading_star : star gammaFive=gammaFive := YM.CF.gradingAdj.star_eq
theorem grading_sq : gammaFive*gammaFive=1 := Paper.five_sq
theorem grading_gamma (a : Fin 4) : gammaFive*gamma a=-(gamma a*gammaFive) := YM.CF.gradingSwap a

theorem spin_projector_star (a : Fin 4) (k : Bool) : (projector a k)ᴴ = projector a k := by
  change star (projector a k)=projector a k
  cases k <;> simp [projector,parity,star_smul,gamma_star]

theorem eigenplane (a : Fin 4) (k : Bool) :
    gamma a*projector a k=parity k • projector a k := by
  cases k <;> simp [projector,parity,gamma_sq,mul_add] <;> module

theorem spin_projector_sq (a : Fin 4) (k : Bool) :
    projector a k*projector a k=projector a k := by
  conv_lhs => lhs; unfold projector
  rw [smul_mul_assoc,add_mul,one_mul,smul_mul_assoc,eigenplane]
  cases k <;> simp [parity] <;> module

theorem rotate_unit (a : Fin 4) : star (rotateSpin a)*rotateSpin a=1 := by
  rw [rotateSpin,star_neg,star_mul,grading_star,gamma_star,neg_mul_neg,
    Matrix.mul_assoc,← Matrix.mul_assoc (gamma a),gamma_sq,one_mul,grading_sq]

theorem exit_spin (a : Fin 4) (k : Bool) :
    parity k • hop a k=-(rotateSpin a*projector a k) := by
  rw [rotateSpin,← neg_eq_iff_eq_neg.mpr (grading_gamma a)]
  simp only [hop,Matrix.mul_assoc,eigenplane,mul_smul_comm,smul_neg,neg_neg]

theorem spin_cancel (a : Fin 4) (k : Bool) :
    (rotateSpin a)ᴴ*(parity k • hop a k) = -projector a k := by
  change star (rotateSpin a)*(parity k • hop a k) = -projector a k
  rw [exit_spin,mul_neg,←mul_assoc,rotate_unit,one_mul]

/-- High→low physical cross Gram: internal transport T_y*T_x†;
the wrap uses T_x=B_x†, T_y=B_y†. Arbitrary actual color factors. -/
theorem actual_spin_color_cancel (a : Fin 4) (k : Bool) (Tx Ty : Color) :
    ((rotateSpin a)ᴴ ⊗ₖ (1:Color)) *
      ((parity k • hop a k) ⊗ₖ (Ty*Txᴴ)) =
      -((projector a k ⊗ₖ Ty)*(projector a k ⊗ₖ Tx)ᴴ) := by
  rw [←mul_kronecker_mul,spin_cancel,one_mul,conjTranspose_kronecker,
    ←mul_kronecker_mul,spin_projector_star,spin_projector_sq]
  ext i j; simp [Matrix.kroneckerMap]

theorem actual_wrap_spin_color_cancel (a : Fin 4) (k : Bool) (Bx By : Color) :
    ((rotateSpin a)ᴴ ⊗ₖ (1:Color)) *
      ((parity k • hop a k) ⊗ₖ (Byᴴ*Bx)) =
      -((projector a k ⊗ₖ Byᴴ)*(projector a k ⊗ₖ Bxᴴ)ᴴ) := by
  have h := actual_spin_color_cancel a k Bxᴴ Byᴴ
  rw [conjTranspose_conjTranspose] at h
  exact h

section Wilson
variable {N : ℕ+}
theorem hop_true_factor (a : Fin 4) :
    hop a true = -(1/2:ℂ) • gammaFive + (1/2:ℂ) • (gammaFive*gamma a) := by
  simp [hop,projector,parity,mul_add]
  module

theorem hop_false_factor (a : Fin 4) :
    hop a false = -(1/2:ℂ) • gammaFive - (1/2:ℂ) • (gammaFive*gamma a) := by
  simp [hop,projector,parity,mul_add]
  module

theorem onSpin_add (X Y : Spin) : onSpin (N:=N) (X+Y)=onSpin X+onSpin Y := by
  ext p q
  by_cases h : p.1=q.1 <;> simp [Paper.onSpin,h,Matrix.add_apply,add_mul]

theorem onSpin_smul_complex (z : ℂ) (X : Spin) :
    onSpin (N:=N) (z • X)=z • onSpin X := by
  ext p q
  simp [Paper.onSpin,Matrix.smul_apply,smul_eq_mul,mul_assoc]

theorem onSpin_sub (X Y : Spin) : onSpin (N:=N) (X-Y)=onSpin X-onSpin Y := by
  rw [sub_eq_add_neg,onSpin_add,Paper.spin_neg,sub_eq_add_neg]

/-- Exact operator identity on the literal current author's Wilson,
retaining BOTH orientations even when n=2 they share sites. -/
theorem actual_wilson_spin_hops (cut : Paper.Lattice N) (U : Paper.GaugeField N) :
    Paper.hermitianWilson cut U = 3 • onSpin (N:=N) gammaFive +
      ∑ a, (onSpin (hop a true)*Paper.hopping cut U a+
        onSpin (hop a false)*star (Paper.hopping cut U a)) := by
  let G := onSpin (N:=N) gammaFive
  have h (a : Fin 4) : G * ((1-(1/2:ℝ) • (hopping cut U a+star (hopping cut U a)))+
      onSpin (gamma a)*((1/2:ℝ) • (hopping cut U a-star (hopping cut U a)))) =
      G + (onSpin (hop a true)*hopping cut U a+onSpin (hop a false)*star (hopping cut U a)) := by
    simp only [hop_true_factor,hop_false_factor,onSpin_add,onSpin_sub,
      onSpin_smul_complex,←Paper.spin_mul]
    have hs (X : FieldOp N) : (1/2:ℝ) • X=(1/2:ℂ) • X := by
      ext p q
      simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
      norm_num
    simp only [hs]
    change G * ((1-(1/2:ℂ) • (hopping cut U a+star (hopping cut U a)))+
      onSpin (gamma a)*((1/2:ℂ) • (hopping cut U a-star (hopping cut U a)))) =
      G + (((-(1/2:ℂ)) • G + (1/2:ℂ) • (G*onSpin (gamma a)))*hopping cut U a+
        ((-(1/2:ℂ)) • G - (1/2:ℂ) • (G*onSpin (gamma a)))*star (hopping cut U a))
    simp only [mul_add,mul_sub,mul_one,sub_mul,add_mul,mul_smul_comm,smul_mul_assoc,mul_assoc]
    module
  unfold Paper.hermitianWilson Paper.wilson
  change G * (-1 + ∑ a,_) = _
  rw [mul_add,mul_neg,mul_one,Matrix.mul_sum]
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  module
end Wilson


section Row
variable {N : ℕ+}

/-- Literal spin multiplication leaves the coordinate and color
unchanged; only the actual four spin entries are summed. -/
theorem spin_mul_read (S : Spin) (M : FieldOp N) (x : Lattice N)
    (s : Fin 4) (c : Fin 3) (q : Component N) :
    (onSpin (N:=N) S*M : FieldOp N) (x,s,c) q = ∑ t : Fin 4,S s t * M (x,t,c) q := by
  classical
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_eq_single c]
    · simp [Paper.onSpin,Matrix.one_apply]
    · intro d _ hd
      simp [Paper.onSpin,Matrix.one_apply,Ne.symm hd]
    · simp
  · intro y _ hy
    apply Finset.sum_eq_zero
    intro t _
    simp [Paper.onSpin,Ne.symm hy]
  · simp

def edgeSign (cut : Lattice N) (x : Lattice N) (i : Fin 4) : ℂ :=
  if x i=cut i then -1 else 1

theorem forward_spin_read (S : Spin) (cut : Lattice N) (U : GaugeField N) (i : Fin 4)
    (x y : Lattice N) (s t : Fin 4) (c d : Fin 3) :
    (onSpin (N:=N) S * hopping cut U i : FieldOp N) (x,s,c) (y,t,d) =
      if x+unitStep i=y then edgeSign cut x i * S s t * adjoint (U (x,i)) c d else 0 := by
  rw [spin_mul_read]
  by_cases h : x+unitStep i=y
  · rw [if_pos h,Finset.sum_eq_single t]
    · simp [Paper.hopping,h,Matrix.one_apply,edgeSign]
    · intro u _ hu
      simp [Paper.hopping,h,Matrix.one_apply,hu]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro u _
    simp [Paper.hopping,h]

theorem backward_spin_read (S : Spin) (cut : Lattice N) (U : GaugeField N) (i : Fin 4)
    (x y : Lattice N) (s t : Fin 4) (c d : Fin 3) :
    (onSpin (N:=N) S * star (hopping cut U i) : FieldOp N) (x,s,c) (y,t,d) =
      if y+unitStep i=x then edgeSign cut y i * S s t * star (adjoint (U (y,i)) d c) else 0 := by
  rw [spin_mul_read]
  by_cases h : y+unitStep i=x
  · rw [if_pos h,Finset.sum_eq_single t]
    · by_cases hh : y i=cut i <;>
        simp [Matrix.star_apply,Paper.hopping,h,Matrix.one_apply,edgeSign,hh]
    · intro u _ hu
      simp [Matrix.star_apply,Paper.hopping,h,Matrix.one_apply,Ne.symm hu]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro u _
    simp [Matrix.star_apply,Paper.hopping,h]

theorem actual_wilson_offsite_row (cut : Lattice N) (U : GaugeField N)
    (x y : Lattice N) (hne : x≠y) (s t : Fin 4) (c d : Fin 3) :
    hermitianWilson cut U (x,s,c) (y,t,d) =
      ∑ i : Fin 4, ((if x+unitStep i=y then edgeSign cut x i * hop i true s t *
        adjoint (U (x,i)) c d else 0) +
      (if y+unitStep i=x then edgeSign cut y i * hop i false s t *
        star (adjoint (U (y,i)) d c) else 0)) := by
  rw [actual_wilson_spin_hops]
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sum_apply,forward_spin_read,backward_spin_read]
  simp [Paper.onSpin,hne]

end Row
#print axioms spin_mul_read
#print axioms forward_spin_read
#print axioms backward_spin_read
#print axioms actual_wilson_offsite_row
#print axioms hop_true_factor
#print axioms hop_false_factor
#print axioms onSpin_add
#print axioms onSpin_smul_complex
#print axioms onSpin_sub
#print axioms actual_wilson_spin_hops
#print axioms actual_wrap_spin_color_cancel
#print axioms gamma_star
#print axioms gamma_sq
#print axioms grading_star
#print axioms grading_sq
#print axioms grading_gamma
#print axioms eigenplane
#print axioms rotate_unit
#print axioms exit_spin
#print axioms spin_projector_star
#print axioms spin_projector_sq
#print axioms spin_cancel
#print axioms actual_spin_color_cancel
end ActualHardTwoSpinLiteral432
