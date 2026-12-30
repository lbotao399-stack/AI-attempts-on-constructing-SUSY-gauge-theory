import Paper.Marginal
import Paper.Physical

/-! # Continuity of the unnormalized gluino integral on positive fibres

A fixed insertion is allowed, including coincident words. Only a
linear functional of the exterior algebra is given a norm. -/

namespace Paper.Berezin
open Matrix Module Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n]

private lemma form_cont (φ : Grass n →ₗ[ℂ] ℂ) :
    Continuous fun M : Matrix n n ℂ => φ (form M) := by
  simp only [form,map_smul,map_sum]
  exact continuous_const.fun_smul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (continuous_id.matrix_elem i j).fun_smul continuous_const)

private lemma power_cont (k : ℕ) (φ : Grass n →ₗ[ℂ] ℂ) :
    Continuous fun M : Matrix n n ℂ => φ (form M ^ k) := by
  induction k generalizing φ with
  | zero => simp only [pow_zero]; exact continuous_const
  | succ k ih =>
    let b := finBasis ℂ (Grass n)
    have e (M : Matrix n n ℂ) : φ (form M^(k+1)) =
        ∑ i, b.coord i (form M^k) • φ (b i * form M) := by
      rw [pow_succ]
      exact Tame.expand (fun _ : Unit => form M^k) (φ ∘ₗ LinearMap.mulRight ℂ (form M)) ()
    simp only [e]
    exact continuous_finsetSum _ fun i _ => (ih (b.coord i)).fun_smul
      (form_cont (φ ∘ₗ LinearMap.mulLeft ℂ (b i)))

theorem continuous (φ : Grass n →ₗ[ℂ] ℂ) :
    Continuous fun M : Matrix n n ℂ => φ (gaussianOn M) := by
  simp only [gaussianOn,map_sum,map_smul]
  exact continuous_finsetSum _ fun i _ => continuous_const.fun_smul (power_cont i φ)

variable {N : ℕ+}

theorem on_fibre (cut : Lattice N) (w : Weight N) (X : Grassmann N)
    {V : GaugeField N} (p : 0 < Retained.density w V) :
    ContinuousAt (fun U => berezinOn (gaussianOn (onSpin chargeConj * overlap cut U) * X)) V := by
  have h : {U : GaugeField N | Regular U} ∈ 𝓝 V := by
    filter_upwards [continuousAt_const.eventually_lt
      (Retained.continuous w).continuousAt p] with U h
    exact Retained.regular w (ne_of_gt h)
  have t := (overlap_continuous cut).continuousAt h
  exact (continuous (berezinOn ∘ₗ LinearMap.mulRight ℂ X)).continuousAt.comp
    ((continuousAt_const (y:=onSpin chargeConj)).mul t)

end
end Paper.Berezin
