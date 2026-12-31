import TargetReconstruction.Statements.AuxiliarySplit
import Paper.Average

namespace TargetReconstruction.Step05
open Matrix Paper
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace SeamMove

variable {N : ℕ+}

lemma row_sq (N : ℕ+) : rowSign N * rowSign N = 1 := by
  rw [rowSign, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext p
  split <;> simp

lemma row_star (N : ℕ+) : star (rowSign N) = rowSign N := by
  rw [rowSign, star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1
  funext p
  simp [apply_ite star]

lemma row_det (N : ℕ+) : det (rowSign N) = 1 := by
  rw [rowSign, det_diagonal, Fintype.prod_prod_type]
  apply Finset.prod_eq_one
  intro x _
  by_cases h : x 3 = ((N.val / 2 : ℕ) : ZMod N.val) <;> norm_num [h, Fintype.card_prod]

/-- Conjugation by the row sign as a real star algebra automorphism. -/
def flip (N : ℕ+) : FieldOp N ≃⋆ₐ[ℝ] FieldOp N :=
  Unitary.conjStarAlgAut ℝ _ ⟨rowSign N, by
    constructor <;> rw [row_star, row_sq]⟩

lemma flip_apply (A : FieldOp N) : flip N A = rowSign N * A * rowSign N := by
  unfold flip
  rw [Unitary.conjStarAlgAut_apply]
  exact congrArg (rowSign N * A * ·) (row_star N)

lemma flip_spin (S : Matrix (Fin 4) (Fin 4) ℂ) : flip N (onSpin S) = onSpin S := by
  have e : onSpin S * rowSign N = rowSign N * onSpin S := by
    apply Matrix.ext
    intro p q
    rw [rowSign, mul_diagonal, diagonal_mul]
    by_cases h : p.1 = q.1
    · rw [h, mul_comm]
    · simp [onSpin, h]
  rw [flip_apply, mul_assoc, e, ← mul_assoc, row_sq, one_mul]

lemma flip_cfc (U : GaugeField N) (f : ℝ → ℝ) :
    flip N (cfc f (hermitianWilson (seam N) U)) = cfc f (movedWilson U) := by
  have h : IsSelfAdjoint (hermitianWilson (seam N) U) := by
    rw [← hermitian_is]
    exact (YM.CF.Lat.frame adjointHom U (seam N)).selfadjoint
  have hc : Continuous (flip N) := by
    simp only [show ⇑(flip N) = fun A => rowSign N * A * rowSign N from funext flip_apply]
    exact (continuous_const.mul continuous_id).mul continuous_const
  rw [movedWilson, ← flip_apply]
  exact StarAlgHomClass.map_cfc (flip N) f _ (Matrix.finite_real_spectrum.continuousOn _)
    hc h (by rw [IsSelfAdjoint, ← map_star, h.star_eq])

lemma trace_moved (U : GaugeField N) (f : ℝ → ℝ) :
    trace (cfc f (movedWilson U)) = trace (cfc f (hermitianWilson (seam N) U)) := by
  rw [← flip_cfc, flip_apply, trace_mul_cycle, row_sq, one_mul]

/-- The cut with its time coordinate moved one step back. -/
def cut (N : ℕ+) : Paper.Lattice N := Function.update (seam N) 3 (seam N 3 - 1)

lemma flip_hopping (U : GaugeField N) (i : Fin 4) :
    flip N (hopping (seam N) U i) = hopping (cut N) U i := by
  rw [flip_apply]
  apply Matrix.ext
  intro p q
  rw [rowSign, mul_diagonal, diagonal_mul, hopping, hopping, of_apply, of_apply]
  by_cases h : p.1 + unitStep i = q.1
  · rw [if_pos h, if_pos h, ← h, Pi.add_apply]
    by_cases hi : i = 3
    · subst i
      simp only [unitStep, Pi.single_eq_same, cut, Function.update_self, seam, eq_sub_iff_add_eq]
      split_ifs <;> simp
    · simp only [unitStep, Pi.single_eq_of_ne (Ne.symm hi), add_zero, cut, Function.update_of_ne hi, seam]
      split_ifs <;> simp
  · rw [if_neg h, if_neg h, mul_zero, zero_mul]

/-- The conjugated operator uses the cut in the reflection plane. -/
lemma movedWilson_eq (U : GaugeField N) :
    movedWilson U = hermitianWilson (cut N) U := by
  rw [movedWilson, ← flip_apply]
  simp only [hermitianWilson, wilson, map_mul, map_add, map_neg, map_one, map_sum, map_sub,
    map_smul, map_star, flip_spin, flip_hopping]

/-- A negative time and its reflection both avoid the row of the seam. -/
lemma avoid_row (he : Even N.val) {x : Paper.Lattice N} (hx : (x 3).valMinAbs < 0) :
    x 3 ≠ seam N 3 ∧ mirrorGluinoSite x 3 ≠ seam N 3 := by
  have avoid (k : ℕ) (hk : k ≤ N.val / 2) : x 3 ≠ (k : ZMod N.val) := by
    intro e
    rw [e, ZMod.valMinAbs_natCast_of_le_half hk] at hx
    omega
  refine ⟨avoid _ le_rfl, ?_⟩
  intro e
  rw [mirrorGluinoSite, Function.update_self] at e
  have sum : seam N 3 + seam N 3 = 0 := by
    unfold seam
    rw [← Nat.cast_add, show N.val / 2 + N.val / 2 = N.val by obtain ⟨k,hk⟩ := he; omega,
      ZMod.natCast_self]
  apply avoid (N.val / 2 - 1) (Nat.sub_le _ _)
  have hn := N.pos
  rw [Nat.cast_sub (by obtain ⟨k,hk⟩ := he; omega), Nat.cast_one]
  change x 3 = seam N 3 - 1
  calc
    _ = -1 - (-1 - x 3) := by abel
    _ = seam N 3 - 1 := by rw [e, sub_eq_add_neg, neg_eq_of_add_eq_zero_left sum]; abel

lemma subst_gluino {p : Component N} (h : p.1 3 ≠ seam N 3) :
    subst (rowSign N) (gluino p) = gluino p := by
  change subst (rowSign N) (gen p) = gen p
  rw [subst_gen, Finset.sum_eq_single p]
  · unfold seam at h
    rw [rowSign, diagonal_apply_eq, if_neg h, one_smul]
  · intro q _ hq
    rw [rowSign, diagonal_apply_ne _ hq.symm, zero_smul]
  · simp

/-- Substitution fixes the past algebra and its mirror pointwise. -/
lemma subst_past (he : Even N.val) {θ : Grassmann N → Grassmann N} (hθ : IsMirror θ)
    {x : Grassmann N} (hx : x ∈ pastSites N) :
    subst (rowSign N) x = x ∧ subst (rowSign N) (θ x) = θ x := by
  unfold pastSites at hx
  induction hx using Algebra.adjoin_induction with
  | mem g hg =>
    obtain ⟨z, α, a, hz, rfl⟩ := hg
    obtain ⟨h, hm⟩ := avoid_row he hz
    refine ⟨subst_gluino h, ?_⟩
    rw [hθ.gluino, map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_smul, subst_gluino (p := (mirrorGluinoSite z, β, a)) hm]
  | algebraMap r =>
    simp only [Algebra.algebraMap_eq_smul_one, hθ.smul, hθ.one, map_smul, map_one, and_self]
  | add a b _ _ ha hb =>
    simp only [hθ.add, map_add, ha.1, hb.1, ha.2, hb.2, and_self]
  | mul a b _ _ ha hb =>
    simp only [hθ.mul, map_mul, ha.1, hb.1, ha.2, hb.2, and_self]

lemma gaussian_add {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    gaussianOn (A + B) = gaussianOn A * gaussianOn B := by
  change grassExp (Paper.form (A + B)) = grassExp (Paper.form A) * grassExp (Paper.form B)
  rw [Paper.form_add, Paper.exp_add (form_even _) (form_even _) (form_body _) (form_body _)]

/-- The mass factors out of the transformed Gaussian. -/
lemma subst_gaussian (u m : ℝ) (U : GaugeField N) :
    subst (rowSign N) (gaussianOn (onSpin chargeConj * auxOperator u m U)) =
      gaussianOn (m • onSpin chargeConj) *
        gaussianOn (onSpin chargeConj * ((1/2:ℝ) • (1 + onSpin gammaFive *
          cfc (fun h : ℝ => Real.tanh (u*h/2)) (movedWilson U)))) := by
  have ht : (rowSign N)ᵀ = rowSign N := diagonal_transpose _
  rw [gaussian_subst, ht, ← flip_apply, map_mul, flip_spin, auxOperator, Complex.coe_smul,
    map_add, map_smul, map_one, map_smul, map_add, map_one, map_mul, flip_spin, flip_cfc,
    mul_add, mul_smul_comm, mul_one, gaussian_add]

end SeamMove

open SeamMove in
theorem seamMove : SeamMove := by
  intro N u m U θ he hθ x hx y hy
  have h := berezin_subst (rowSign N)
    (gaussianOn (onSpin chargeConj * auxOperator u m U) * (θ x * y))
  rw [row_det, one_mul, map_mul (subst (rowSign N)), map_mul (subst (rowSign N)),
    (subst_past he hθ hx).2, (subst_past he hθ hy).1,
    subst_gaussian] at h
  unfold heatState
  rw [trace_moved, mul_smul_comm, smul_mul_assoc, map_smul berezin, smul_eq_mul]
  exact congrArg ((auxWeight u U : ℂ) * ·) h.symm


end
end TargetReconstruction.Step05
