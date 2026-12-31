import ChargeLimit.EquationForce

/-! Charge conjugation is a signed sitewise permutation. Skewness
transfers differentiated row estimates to columns without a dimension loss. -/
noncomputable section
open Paper Matrix Filter YM.CF
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tail
attribute [local instance] YM.CF.opCStarAlgebra

open Equation (Edge)
variable {N : ℕ+} {V : GaugeField N} {cut : Lattice N} {e : Edge N} {r : Bool} {a : Fin 3}

def mate (s : Fin 4) : Fin 4 := ![1,0,3,2] s

def partner (p : Component N) : Component N := (p.1,mate p.2.1,p.2.2)

@[simp] lemma same (p : Component N) : (partner p).1 = p.1 := rfl

@[simp] lemma twice (p : Component N) : partner (partner p) = p := by
  rcases p with ⟨x,s,b⟩
  fin_cases s <;> rfl

lemma mate_norm (s : Fin 4) : ‖chargeConj s (mate s)‖ = 1 := by
  fin_cases s <;> simp [chargeConj,mate]

lemma apart (s t : Fin 4) (h : t ≠ mate s) : chargeConj s t = 0 := by
  fin_cases s <;> fin_cases t <;> simp_all [chargeConj,mate]

theorem charged_norm (M : FieldOp N) (p q : Component N) :
    ‖(onSpin chargeConj * M : FieldOp N) p q‖ = ‖M (partner p) q‖ := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (partner p)]
  · rw [norm_mul]
    have h : ‖(onSpin (N:=N) chargeConj) p (partner p)‖ = 1 := by
      simpa [partner,onSpin] using mate_norm p.2.1
    rw [h,one_mul]
  · rintro ⟨y,t,c⟩ _ h
    rcases p with ⟨x,s,b⟩
    by_cases hx : x = y
    · subst y
      by_cases hc : b = c
      · subst c
        have k : t ≠ mate s := fun e => h (by rw [e]; rfl)
        simp [onSpin,apart s t k]
      simp [onSpin,Matrix.one_apply,hc]
    simp [onSpin,hx]
  simp

theorem swap {D : FieldOp N} (h : (onSpin chargeConj * D)ᵀ = -(onSpin chargeConj * D))
    (p q : Component N) :
    ‖D p q‖ = ‖D (partner q) (partner p)‖ := by
  have e := congrArg (fun M : FieldOp N => M q (partner p)) h
  change (onSpin chargeConj * D : FieldOp N) (partner p) q = -(onSpin chargeConj * D : FieldOp N) q (partner p) at e
  have f := congrArg norm e
  rw [charged_norm,norm_neg,charged_norm,twice] at f
  exact f

end ChargeLimit.Tail
