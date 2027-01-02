import HeatComparison
import Paper.Target

/-! # Step 05. Actual adjoint Wilson kernel and all fixed Grassmann marks

The time is the `u` of `TargetReconstruction.auxOperator`. The formulas below
expand that operator to avoid pulling in the whole reconstruction dependency graph.
The gauge integration and the fit are separate. -/

namespace Paper.Reflection
open Matrix YM.CF
open scoped Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra

variable {N : ℕ+}

private lemma band_fine (cut : Lattice N) (U : GaugeField (N*2))
    (h : Regular (fermionLinks U)) : Safe (hermitianWilson cut (fermionLinks U)) := by
  have s := YM.CF.Lat.band adjointHom (fermionLinks U) cut (plaq_regular _ h)
  rwa [hermitian_is] at s

private lemma chir_fine (N : ℕ+) : ‖onSpin (N := N) gammaFive‖ = 1 := by
  have e : (YM.CF.Lat.frame adjointHom (fun _ => 1 : GaugeField N) 0).chir =
      onSpin gammaFive := spin_is YM.CF.grading
  rw [← e]
  exact YM.CF.WilsonFrame.chir_norm _

/-- All masses in additive convention, all admissible two-hop backgrounds.
Only the hermitian Wilson operator has to lie in the cutoff band. -/
theorem fine_kernel_bound (cut : Lattice N) (U : GaugeField (N*2)) (h : Regular (fermionLinks U))
    {u : ℝ} (hu : 0 ≤ u) (m : ℝ) :
    ‖(m:ℂ) • (1 : FieldOp N) + (1/2:ℝ) • (1 + onSpin gammaFive *
      cfc (fun x : ℝ => Real.tanh (u*x/2)) (hermitianWilson cut (fermionLinks U))) -
      overlap cut (fermionLinks U)‖ ≤ |m| + Real.exp (-u * Real.sqrt (1/2)) :=
  heat_kernel_bound (band_fine cut U h) _ (chir_fine N) hu m

/-- Insertion in the original order, with arbitrary parity, at every rank. -/
theorem fine_marked_bound (F : Grassmann N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (cut : Lattice N) (U : GaugeField (N*2)), Regular (fermionLinks U) →
      ∀ u m : ℝ, 0 ≤ u → |m| ≤ 1 →
      let B := (m:ℂ) • (1 : FieldOp N) + (1/2:ℝ) • (1 + onSpin gammaFive *
        cfc (fun x : ℝ => Real.tanh (u*x/2)) (hermitianWilson cut (fermionLinks U)))
      ‖berezin (gaussian (onSpin chargeConj * B) * F) -
        berezin (gaussian (onSpin chargeConj * overlap cut (fermionLinks U)) * F)‖ ≤
          K * (|m| + Real.exp (-u * Real.sqrt (1/2))) := by
  obtain ⟨K, hk, hp⟩ := heat_marked_bound (onSpin (N := N) chargeConj)
    (fun i j => gluino i * gluino j) (berezin.comp (LinearMap.mulRight ℂ F)) _ (chir_fine N)
  exact ⟨K, hk, fun cut U h u m hu hm => hp _ (band_fine cut U h) u m hu hm⟩

/-- The residual log-weight after retaining the full gauge-dependent trace.
The component count gives half-dimension 6 N⁴ for one Majorana field. -/
theorem fine_weight_bound (cut : Lattice N) (U : GaugeField (N*2)) (h : Regular (fermionLinks U))
    {u : ℝ} (hu : 0 ≤ u) :
    let A := hermitianWilson cut (fermionLinks U)
    (Matrix.trace (cfc (fun x : ℝ => Real.log (Real.cosh (u*x/2))) A)).re / 2 -
      (u / 4 * (Matrix.trace (cfc (fun x : ℝ => |x|) A)).re -
        6 * (N.val:ℝ)^4 * Real.log 2) ∈
      Set.Icc 0 (6 * (N.val:ℝ)^4 * Real.exp (-u * Real.sqrt (1/2))) := by
  have hcard : (Fintype.card (Component N) : ℝ) / 2 = 6 * (N.val:ℝ)^4 := by
    simp only [Component, Lattice, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    push_cast
    ring
  have e := heat_weight_bound (band_fine cut U h) hu
  rw [hcard] at e
  exact e

-- Cutoff-dependent word bounds

/-- A single bound for a varying insertion. The condition on its coordinates
is the bounded half of `Paper.Tame`. This allows the field strengths and
entire smeared products to depend on all the fine links. -/
theorem fine_word_bound [Module.Finite ℂ (Grassmann N)]
    (F : GaugeField (N*2) → Grassmann N)
    (hF : ∀ L : Grassmann N →ₗ[ℂ] ℂ, ∃ C : ℝ, ∀ U, ‖L (F U)‖ ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (cut : Lattice N) (U : GaugeField (N*2)), Regular (fermionLinks U) →
      ∀ u m : ℝ, 0 ≤ u → |m| ≤ 1 →
      let B := (m:ℂ) • (1 : FieldOp N) + (1/2:ℝ) • (1 + onSpin gammaFive *
        cfc (fun x : ℝ => Real.tanh (u*x/2)) (hermitianWilson cut (fermionLinks U)))
      ‖berezin (gaussian (onSpin chargeConj * B) * F U) -
        berezin (gaussian (onSpin chargeConj * overlap cut (fermionLinks U)) * F U)‖ ≤
          K * (|m| + Real.exp (-u * Real.sqrt (1/2))) := by
  let b := Module.finBasis ℂ (Grassmann N)
  choose K hK h using fun i => fine_marked_bound (b i)
  choose C hC using fun i => hF (b.coord i)
  have nonneg (i) : 0 ≤ C i := (norm_nonneg _).trans (hC i (fun _ => 1))
  refine ⟨∑ i, C i * K i, Finset.sum_nonneg fun i _ => mul_nonneg (nonneg i) (hK i), ?_⟩
  intro cut U hr u m hu hm B
  have expand (M : FieldOp N) : berezin (gaussian M * F U) =
      ∑ i, (b.coord i (F U)) * berezin (gaussian M * b i) := by
    conv_lhs => rw [← b.sum_repr (F U)]
    rw [Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_smul_comm, map_smul, smul_eq_mul]
    rfl
  rw [expand, expand, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [← mul_sub, norm_mul, mul_assoc]
  exact mul_le_mul (hC i U) (h i cut U hr u m hu hm) (norm_nonneg _) (nonneg i)
end Paper.Reflection
