import Step08ActualAxisSwapOverlap
import Step08ActualReflectionGrassmann
namespace Paper
open Matrix Complex
noncomputable section
variable {N : ℕ+}

theorem permuteSite_swap_involution (i j : Fin 4) :
    Function.Involutive (permuteSite (N:=N) (Equiv.swap i j)) := by
  intro x
  funext k
  simp [permuteSite,Equiv.symm_swap,Equiv.swap_apply_self]

theorem axisSwapComponent_involution (i j : Fin 4) :
    Function.Involutive (permuteComponent (N:=N) (Equiv.swap i j)) := by
  rintro ⟨x,s,a⟩
  change (permuteSite (Equiv.swap i j) (permuteSite (Equiv.swap i j) x),s,a)=(x,s,a)
  rw [permuteSite_swap_involution]

theorem axisSwapComponent_inv (i j : Fin 4) :
    (permuteComponent (N:=N) (Equiv.swap i j))⁻¹=permuteComponent (Equiv.swap i j) := by
  apply Equiv.ext
  intro p
  exact ((Equiv.apply_eq_iff_eq_symm_apply (permuteComponent (Equiv.swap i j))).mp
    (axisSwapComponent_involution i j p)).symm

def axisSwapPermutationMatrix (N : ℕ+) (i j : Fin 4) : FieldOp N :=
  (permuteComponent (N:=N) (Equiv.swap i j)).permMatrix ℂ

theorem axisSwapPermutationMatrix_transpose (i j : Fin 4) :
    (axisSwapPermutationMatrix N i j)ᵀ=axisSwapPermutationMatrix N i j := by
  unfold axisSwapPermutationMatrix
  rw [transpose_permMatrix,axisSwapComponent_inv]

theorem axisSwapPermutationMatrix_conj (i j : Fin 4) (A : FieldOp N) :
    axisSwapPermutationMatrix N i j*A*axisSwapPermutationMatrix N i j=axisSitePull (Equiv.swap i j) A := by
  unfold axisSwapPermutationMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
  ext p q
  rw [axisSitePull_apply]
  change A (permuteComponent (Equiv.swap i j) p) ((permuteComponent (Equiv.swap i j)).symm q)=_
  rw [show (permuteComponent (N:=N) (Equiv.swap i j)).symm=permuteComponent (Equiv.swap i j) from axisSwapComponent_inv i j]

theorem axisSwapPermutationMatrix_square (i j : Fin 4) :
    axisSwapPermutationMatrix N i j*axisSwapPermutationMatrix N i j=1 := by
  have h := axisSwapPermutationMatrix_conj (N:=N) i j (1:FieldOp N)
  rw [mul_one,map_one] at h
  exact h

theorem axisSwapPermutationMatrix_charge (i j : Fin 4) :
    (axisSwapPermutationMatrix N i j)ᵀ*onSpin chargeConj*axisSwapPermutationMatrix N i j=onSpin chargeConj := by
  rw [axisSwapPermutationMatrix_transpose,axisSwapPermutationMatrix_conj,axisSitePull_spin]

def axisSwapSourceFrame (N : ℕ+) (i j : Fin 4) : FieldOp N :=
  axisSwapPermutationMatrix N i j*onSpin (axisSwapSpin i j)

theorem axisSwapSourceFrame_charge (i j : Fin 4) (h : i≠j) :
    (axisSwapSourceFrame N i j)ᵀ*onSpin chargeConj*axisSwapSourceFrame N i j=onSpin chargeConj := by
  unfold axisSwapSourceFrame
  have hs : (onSpin (N:=N) (axisSwapSpin i j))ᵀ*onSpin chargeConj*onSpin (axisSwapSpin i j)=onSpin chargeConj := by
    rw [spin_transpose,spin_mul,spin_mul,(actual_axisSwapSpin_binding i j h).2.1]
  rw [transpose_mul]
  calc
    _ = (onSpin (axisSwapSpin i j))ᵀ *
        ((axisSwapPermutationMatrix N i j)ᵀ*onSpin chargeConj*axisSwapPermutationMatrix N i j)*
        onSpin (axisSwapSpin i j) := by noncomm_ring
    _ = _ := by rw [axisSwapPermutationMatrix_charge,hs]

theorem axisSwapSourceFrame_det (i j : Fin 4) (h : i≠j) :
    det (axisSwapSourceFrame N i j)=1 := by
  have hp := pfaffian_congr (pairs N) (onSpin chargeConj) (axisSwapSourceFrame N i j)
  rw [axisSwapSourceFrame_charge i j h] at hp
  have hz : (det (axisSwapSourceFrame N i j)-1)*pfaffian (pairs N) (onSpin chargeConj)=0 := by
    linear_combination -hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right charge_ne)

theorem axisSwap_charge_operator_congr (i j : Fin 4) (h : i≠j) (A : FieldOp N) :
    onSpin chargeConj*actualLinearAxisSwap i j h A =
      (axisSwapSourceFrame N i j)ᵀ*(onSpin chargeConj*A)*axisSwapSourceFrame N i j := by
  let S := onSpin (N:=N) (axisSwapSpin i j)
  let P := axisSwapPermutationMatrix N i j
  let C : FieldOp N := onSpin chargeConj
  have hS2 : S*S=1 := by
    dsimp only [S]; rw [spin_mul,(actual_axisSwapSpin_binding i j h).1,spin_one]
  have hSC : Sᵀ*C*S=C := by
    dsimp only [S,C]; rw [spin_transpose,spin_mul,spin_mul,(actual_axisSwapSpin_binding i j h).2.1]
  have hP2 : P*P=1 := axisSwapPermutationMatrix_square i j
  have hPC : Pᵀ*C*P=C := axisSwapPermutationMatrix_charge i j
  have hCS : C*S=Sᵀ*C := by
    calc
      _ = (Sᵀ*C*S)*S := by rw [hSC]
      _ = _ := by rw [mul_assoc,hS2,mul_one]
  have hCP : C*P=Pᵀ*C := by
    calc
      _ = (Pᵀ*C*P)*P := by rw [hPC]
      _ = _ := by rw [mul_assoc,hP2,mul_one]
  rw [actualLinearAxisSwap_apply,←axisSwapPermutationMatrix_conj]
  change C*(S*(P*A*P)*S)=(P*S)ᵀ*(C*A)*(P*S)
  rw [transpose_mul]
  calc
    _ = (C*S)*P*A*P*S := by noncomm_ring
    _ = (Sᵀ*C)*P*A*P*S := by rw [hCS]
    _ = Sᵀ*(C*P)*A*P*S := by noncomm_ring
    _ = Sᵀ*(Pᵀ*C)*A*P*S := by rw [hCP]
    _ = _ := by noncomm_ring

/-- Undivided actual Berezin source, including possible zero Pfaffian. -/
theorem actual_axisSwap_centered_berezin (i j : Fin 4) (h : i≠j) (d : ZMod N.val)
    (U : GaugeField N) (hU : Regular U) (A : Grassmann N) :
    berezinOn (gaussianOn (onSpin chargeConj*overlap (fun _=>d) (permuteGauge (Equiv.swap i j) U))*
      subst (axisSwapSourceFrame N i j) A)=
    berezinOn (gaussianOn (onSpin chargeConj*overlap (fun _=>d) U)*A) := by
  have hc := axisSwap_charge_operator_congr i j h (overlap (fun _=>d) U)
  rw [actualOverlap_axisSwap i j h d U hU] at hc
  exact berezin_change hc.symm (axisSwapSourceFrame_det i j h) A

#print axioms axisSwapComponent_involution
#print axioms axisSwapPermutationMatrix_conj
#print axioms axisSwapSourceFrame_charge
#print axioms axisSwapSourceFrame_det
#print axioms axisSwap_charge_operator_congr
#print axioms actual_axisSwap_centered_berezin
end
end Paper
