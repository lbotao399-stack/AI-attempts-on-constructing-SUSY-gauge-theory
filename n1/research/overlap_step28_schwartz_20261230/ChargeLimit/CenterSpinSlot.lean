import ChargeLimit.CenterRow
import ChargeLimit.EquationShift

/-! Remove the two charge matrices in the actual clover shift.
The remaining slot has the positive β/2 convention. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

def slot (β : ℝ) (x : Lattice N) (α t : Fin 4) (a : Fin 3)
    (U : GaugeField (N*2)) : ℂ :=
  (β/2) * ∑ i, ∑ j, Clover.strength U x i j a * (gamma i * gamma j) α t

lemma shift_eq (β : ℝ) (x : Lattice N) (α s : Fin 4) (a : Fin 3)
    (U : GaugeField (N*2)) :
    Equation.shift β x α s a U = ∑ t, slot β x α t a U * chargeConj s t := by
  have skew' (t : Fin 4) : chargeConj s t = -chargeConj t s :=
    congrArg (fun B : Matrix (Fin 4) (Fin 4) ℂ => B t s) charge_skew
  have entry (i j : Fin 4) : (gamma i * gamma j * chargeConj) α s =
      ∑ t, (gamma i * gamma j) α t * chargeConj t s := Matrix.mul_apply
  unfold Equation.shift slot
  simp only [entry,Finset.mul_sum,Finset.sum_mul,skew',neg_mul,mul_neg,
    Finset.sum_neg_distrib,mul_assoc,neg_inj]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

lemma spin_contract (D : FieldOp N) (x : Lattice N) (t : Fin 4) (a : Fin 3) :
    (∑ s, chargeConj s t • row (C N * D) (x,s,a)) = row D (x,t,a) := by
  rw [← row_sum D (x,t,a)]
  conv_rhs => rw [Fintype.sum_prod_type]
  symm
  rw [Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single a]
    · simp [C,onSpin]
    · intro b _ h
      simp [C,onSpin,Matrix.one_apply,h]
    simp
  · intro y _ hy
    exact Finset.sum_eq_zero fun sa _ => by simp [C,onSpin,hy]
  simp

end ChargeLimit.Center
