import ActualOldThreeFormRange432
import ActualHistoryC3HermitianReal432
import ActualHistoryC3GammaYoung432

/-! Actual three-form Hodge identity in the literal physical face
roster, with the conjugate coefficients of the *same* differential.
This gives the exact orthogonal kernel and complement, not a
new matrix with fitted singular values. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

def actualHistQNormSq432 (p:HistMomentum):ℝ:=∑a:Fin 4,‖histQ p a‖^2

theorem actualHistWedgeAdjointCoeff432 (r:ℕ)(p:HistMomentum):
    (histDnext r p)ᴴ=∑a:Fin 4,(star (histQ p a)) • actualOldExteriorInsertionTranspose432 r a:=by
  ext I J
  rw [Matrix.conjTranspose_apply,←actualOldExteriorLinearWedgeAtQ432,actualOldExteriorWedgeCoeffRead432]
  simp only [star_sum,star_mul,star_intCast,Matrix.sum_apply,Matrix.smul_apply,
    actualOldExteriorInsertionTranspose432,smul_eq_mul,mul_comm]

theorem actualHistThreeFormHodgeIdentity432 (p:HistMomentum):
    histDnext 2 p*(histDnext 2 p)ᴴ+(histDnext 3 p)ᴴ*histDnext 3 p=
      (actualHistQNormSq432 p:ℂ) • (1:Matrix HistThree HistThree ℂ):=by
  rw [actualHistWedgeAdjointCoeff432 2 p,actualHistWedgeAdjointCoeff432 3 p]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,←Finset.sum_add_distrib,
    ←smul_add]
  have h(a:Fin 4):histDnext 2 p*actualOldExteriorInsertionTranspose432 2 a+
      actualOldExteriorInsertionTranspose432 3 a*histDnext 3 p=
        histQ p a • (1:Matrix HistThree HistThree ℂ):=
    actualOldExteriorWedgeAnticommutator432 (histQ p) a
  simp_rw [h,smul_smul]
  rw [←Finset.sum_smul]
  congr 1
  unfold actualHistQNormSq432
  push_cast
  apply Finset.sum_congr rfl
  intro a _
  have h:=Complex.normSq_eq_conj_mul_self (z:=histQ p a)
  rw [Complex.normSq_eq_norm_sq] at h
  push_cast at h
  exact h.symm

theorem actualHistQNormSqPositive432 (p:HistMomentum)(h:histQ p≠0):
    0<actualHistQNormSq432 p:=by
  obtain ⟨a,ha⟩:∃a,histQ p a≠0:=by
    by_contra hn
    push_neg at hn
    exact h (funext hn)
  unfold actualHistQNormSq432
  have hpos:0<‖histQ p a‖^2:=pow_pos (norm_pos_iff.mpr ha) _
  exact hpos.trans_le (Finset.single_le_sum (f:=fun i:Fin 4=>‖histQ p i‖^2) (fun i _=>sq_nonneg ‖histQ p i‖) (Finset.mem_univ a))

theorem actualHistThreeFormKernelRange432 (p:HistMomentum)(h:histQ p≠0)
    (z:HistThree→ℂ)(hz:histDnext 3 p *ᵥ z=0):
    ∃u:HistTwo→ℂ,histDnext 2 p *ᵥ u=z:=
  actualOldThreeFormWedgeRange432 (histQ p) h z hz

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistThreeFormHodgeIdentity432
#print axioms Step17Source.Occupied.HardTwo.actualHistThreeFormKernelRange432
