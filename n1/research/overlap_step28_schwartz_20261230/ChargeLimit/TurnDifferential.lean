import ChargeLimit.TurnWilson

/-! Holomorphic Wilson coefficients, with a transpose in the reverse direction. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.ComplexLink

open Matrix
open Tree (Vec Mat)
variable {i j a b : Fin 3} {z : ℂ} {v : Vec}

open Relative (Bound)
open Propagator (green)
variable {N : ℕ+} {cut : Lattice N} {k : Fin 4} {A : Tree.Links N}
variable {u : Lattice N → ℝ} {L : Lattice N → Color} {s : ℝ}

open Chart.Coordinates (vector vector_bound total_nonneg total_norm)
variable {x : Lattice N} {P : Patch}

open Relative (core width)

def pack (N : ℕ+) : (Component N → Component N → ℂ) →ₗ[ℂ] FieldOp N where
  toFun := Matrix.of
  map_add' := by intro X Y; rfl
  map_smul' := by intro s X; rfl

lemma field_diff {H : ℂ → FieldOp N}
    (h : ∀ p q, Differentiable ℂ (fun z => H z p q)) : Differentiable ℂ H := by
  have he : Differentiable ℂ (fun z => fun p q => H z p q) :=
    differentiable_pi.mpr fun i => differentiable_pi.mpr fun j => h i j
  exact (pack N).toContinuousLinearMap.differentiable.comp he

lemma entry (cut : Lattice N) (k : Fin 4) (A : Tree.Links N) (p q : Component N) :
    Differentiable ℂ (fun z => forward cut k A z p q) := by
  simp only [forward,place,Matrix.of_apply,block,Matrix.smul_apply,Matrix.sub_apply]
  by_cases h : shift N k p.1 = q.1 ∧ p.2.1 = q.2.1
  · simp only [if_pos h,smul_eq_mul]
    exact (differentiable_const _).mul (((diff_color _ _).comp (diff_ray _)).sub
      (differentiable_const _))
  simp only [if_neg h]
  exact (differentiable_const _)

lemma axis_diff (cut : Lattice N) (k : Fin 4) (A : Tree.Links N) :
    Differentiable ℂ (fun z => spin k (forward cut k A z) (backward cut k A z)) := by
  have hf : Differentiable ℂ (forward cut k A) := field_diff (entry cut k A)
  have hb : Differentiable ℂ (backward cut k A) :=
    field_diff fun p q => entry cut k A q p
  unfold spin
  fun_prop

theorem wilson_diff (cut : Lattice N) (A : Tree.Links N) :
    Differentiable ℂ (wilson cut A) := by
  exact (differentiable_const _).add ((differentiable_const _).mul
    (Differentiable.fun_sum fun k _ => axis_diff cut k A))

end ChargeLimit.ComplexLink
