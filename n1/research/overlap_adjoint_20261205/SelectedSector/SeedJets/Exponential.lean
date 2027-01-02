import SeedJets.Paid

/-! The same unscaled Lie basis and fundamental exponential in the Hilbert operator norm. Unitarity permits dyadic subdivision with constant one. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 HeldChart Matrix NormedSpace Filter Topology MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator ContDiff ENNReal

def generator : (Fin 3 → ℝ) →L[ℝ] Mat2 :=
  lie.toLinearMap.toContinuousLinearMap

def decode : Mat2 →L[ℝ] (Fin 3 → ℝ) :=
  vector.toLinearMap.toContinuousLinearMap

def forward (x : Fin 3 → ℝ) : Mat2 := fundamental (link x)

theorem read (x : Fin 3 → ℝ) : decode (generator x) = x := vector_lie x

theorem unitary_link (U : SU2) : fundamental U ∈ unitary Mat2 := U.val.property

theorem regular_exp : ContDiff ℝ ∞ forward := by
  have p : ContDiff ℝ ∞ (exp : Mat2 → Mat2) :=
    contDiff_iff_contDiffAt.mpr fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt
  exact p.comp generator.contDiff

theorem derivative_zero : fderiv ℝ forward 0 = generator := by
  have h : HasFDerivAt exp (1 : Mat2 →L[ℝ] Mat2) (generator 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  exact (h.comp 0 generator.hasFDerivAt).fderiv

theorem double : (forward ∘ (fun x => x+x)) = forward * forward := by
  ext x : 1
  change exp (lie (x+x)) = exp (lie x)*exp (lie x)
  rw [map_add,Matrix.exp_add_of_commute _ _ (Commute.refl _)]

theorem doubled (x v : Fin 3 → ℝ) :
    fderiv ℝ forward (x+x) v + fderiv ℝ forward (x+x) v =
      forward x * fderiv ℝ forward x v + fderiv ℝ forward x v * forward x := by
  have d := regular_exp.differentiable (by simp)
  have a := (hasFDerivAt_id (𝕜 := ℝ) x).add (hasFDerivAt_id x)
  have g := (d ((id + id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) x)).hasFDerivAt.comp x a
  rw [show (id + id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) = fun y => y+y by rfl,double] at g
  have e := g.unique ((d x).hasFDerivAt.mul' (d x).hasFDerivAt)
  have f := DFunLike.congr_fun e v
  change fderiv ℝ forward (x+x) (v+v) = _ at f
  rw [map_add] at f
  exact f

theorem half_step (x v : Fin 3 → ℝ) :
    ‖fderiv ℝ forward (x+x) v‖ ≤ ‖fderiv ℝ forward x v‖ := by
  have h := norm_add_le (forward x * fderiv ℝ forward x v) (fderiv ℝ forward x v * forward x)
  rw [← doubled,← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  unfold forward at h
  rw [CStarRing.norm_mem_unitary_mul _ (unitary_link _),
    CStarRing.norm_mul_mem_unitary _ (unitary_link _)] at h
  exact le_of_mul_le_mul_left (h.trans_eq (two_mul _).symm) (by norm_num : (0:ℝ) < 2)

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.generator
#print axioms XuGap.SeedJets.decode
#print axioms XuGap.SeedJets.forward
#print axioms XuGap.SeedJets.read
#print axioms XuGap.SeedJets.unitary_link
#print axioms XuGap.SeedJets.regular_exp
#print axioms XuGap.SeedJets.derivative_zero
#print axioms XuGap.SeedJets.double
#print axioms XuGap.SeedJets.doubled
#print axioms XuGap.SeedJets.half_step
