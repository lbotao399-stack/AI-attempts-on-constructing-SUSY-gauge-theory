import ChargeLimit.OperatorPolynomial
import Paper.TargetTests

/-! Invert the actual Pauli coefficients on finite words.
Each of the four translations is a symmetric polynomial. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}
open Complex Physical Flux
variable {q : Action D} {χ : Fin 3} {i : Fin 2}

lemma inverse_weight (μ ν : Fin 4) :
    (∑ j, ∑ i, (sigma μ j i/4) * mixedWeight i j ν) =
      if μ = ν then 1 else 0 := by
  have e : (∑ j, ∑ i, (sigma μ j i/4) * mixedWeight i j ν) =
      Matrix.trace (sigma μ * sigma ν) / 2 := by
    simp only [mixedWeight,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e,Frames.trace_sigma]
  split <;> norm_num

lemma resolve_lower (v : ∀ x, q.Built x) (μ : Fin 4) :
    (∑ j, ∑ i, (sigma μ j i/4) • q.anti i j) = q.lower μ := by
  have e (i j) : q.anti i j = q.translation i j := LinearMap.ext fun x => (v x).close i j
  simp only [e,Action.translation,Finset.smul_sum,smul_smul]
  conv_lhs =>
    enter [2,j]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,inverse_weight]
  simp

namespace Gaps.Expression

lemma anti (q : Action D) (i j : Fin 2) :
    Expression q (q.anti i j) (q.anti j i) :=
  ((charge true i).mul (charge false j)).add ((charge false j).mul (charge true i))

lemma lower (v : ∀ x, q.Built x) (μ : Fin 4) :
    Expression q (q.lower μ) (q.lower μ) := by
  have h (j i : Fin 2) : Expression q ((sigma μ j i/4) • q.anti i j)
      ((sigma μ i j/4) • q.anti j i) := by
    have hs : star (sigma μ j i) = sigma μ i j :=
      congrArg (fun M => M i j) (Paper.sigma_adjoint μ)
    simpa only [star_div₀,hs,star_ofNat] using smul (sigma μ j i/4) (anti q i j)
  have ht := sum Finset.univ _ _ (fun j => sum Finset.univ _ _ (h j))
  rw [resolve_lower v,Finset.sum_comm,resolve_lower v] at ht
  exact ht

theorem momentum (b : Calculus G S q χ) (h : MatesOn G S q ⊤) (μ : Fin 4) (C : Carrier G) :
    IsSelfAdjoint (C.op (q.lower μ)).closure :=
  (lower b.built μ).selfadjoint b h C

end Gaps.Expression
end ChargeLimit.Heat
