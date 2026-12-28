import XuGap.IndexSymmetry

/-!
# The symmetric single-Majorana generator at the actual cutoff

The two projection identities imply the Ginsparg–Wilson relation
and the explicit massive breaking with the order of factors fixed.
-/

noncomputable section
open Matrix
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem ProjectionPair.anticommute (T : ProjectionPair I) :
    (T.P+T.Q-1)*(T.P-T.Q) + (T.P-T.Q)*(T.P+T.Q-1) = 0 := by
  simp only [sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,T.sqP,T.sqQ]
  abel

def originalAxial (r : ActualU1FiniteRegulator) (U : r.gaugeConfig) : Op r.geometry.n :=
  chir * (1-r.actualD U)

variable {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}

theorem original_ginsparg_wilson (h : originalActive r U) :
    (1-r.actualD U)*chir*r.actualD U + r.actualD U*chir*(1-r.actualD U) = 0 := by
  have he := congrArg (fun M => chir * M) (originalPlanes h).anticommute
  dsimp only at he
  rw [originalPlanes_difference,originalPlanes_sum,mul_add,mul_zero] at he
  simp only [← Matrix.mul_assoc,original_chir_square,one_mul] at he
  exact he

theorem original_chir_charge (n : ℕ) [NeZero n] :
    (chir (n := n))ᵀ * charge = charge * chir := by
  have he := charge_chir_skew n
  rw [transpose_mul,original_charge_skew,mul_neg,neg_inj] at he
  exact he

theorem original_dirac_charge (h : originalActive r U) :
    (r.actualD U)ᵀ * charge = charge * r.actualD U := by
  have he := actualU1Form_skew r U h
  change (charge * r.actualD U)ᵀ = -(charge * r.actualD U) at he
  rw [transpose_mul,original_charge_skew,mul_neg,neg_inj] at he
  exact he

theorem originalAxial_dual (h : originalActive r U) :
    (originalAxial r U)ᵀ * charge = charge * (1-r.actualD U) * chir := by
  rw [originalAxial,transpose_mul,Matrix.mul_assoc,original_chir_charge,
    ← Matrix.mul_assoc,transpose_sub,transpose_one,sub_mul,one_mul,
    original_dirac_charge h,mul_sub charge,mul_one]

theorem originalAxial_symmetry (h : originalActive r U) :
    (originalAxial r U)ᵀ * actualU1Form r U + actualU1Form r U * originalAxial r U = 0 := by
  change (originalAxial r U)ᵀ * (charge * r.actualD U) +
    charge * r.actualD U * originalAxial r U = 0
  rw [← Matrix.mul_assoc,originalAxial_dual h,originalAxial]
  have he := congrArg (fun M => charge * M) (original_ginsparg_wilson h)
  dsimp only at he
  rw [mul_add,mul_zero] at he
  simp only [Matrix.mul_assoc] at he ⊢
  exact he

end XuGap

#print axioms XuGap.ProjectionPair.anticommute
#print axioms XuGap.original_ginsparg_wilson
#print axioms XuGap.original_chir_charge
#print axioms XuGap.original_dirac_charge
#print axioms XuGap.originalAxial_dual
#print axioms XuGap.originalAxial_symmetry
