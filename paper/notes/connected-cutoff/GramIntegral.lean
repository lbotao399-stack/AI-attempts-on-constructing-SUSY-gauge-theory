import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrated positivity of a measurable kernel by independent sampling

If every finite sample sum is nonnegative, then its expectation is the
diagonal term times n plus the two-sample integral times n(n−1). The
diagonal costs only one copy after division by n. No continuity or
pointwise representation by measurable square roots is required.
-/
namespace Paper.Reflection
open MeasureTheory ProbabilityTheory
noncomputable section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem sample_eval {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} {g : Y → Z} {f : Z → ℝ}
    (hg : MeasurePreserving g ν ρ) (hf : Integrable f ρ) :
    Integrable (fun x => f (g x)) ν ∧ (∫ x, f (g x) ∂ν) = ∫ y, f y ∂ρ := by
  refine ⟨hg.integrable_comp_of_integrable hf,?_⟩
  have hm : AEStronglyMeasurable f (ν.map g) := hg.map_eq.symm ▸ hf.aestronglyMeasurable
  exact (integral_map hg.measurable.aemeasurable hm).symm.trans (by rw [hg.map_eq])

variable (f : X → X → ℝ)
variable (hi : Integrable (Function.uncurry f) (μ.prod μ))
variable (hd : Integrable (fun x => f x x) μ)
include hi hd

private theorem sample_term {n : ℕ} (i j : Fin n) :
    Integrable (fun x : Fin n → X => f (x i) (x j)) (Measure.pi fun _ => μ) ∧
    (∫ x : Fin n → X, f (x i) (x j) ∂Measure.pi fun _ => μ) =
      (∫ z, Function.uncurry f z ∂μ.prod μ) +
      if i=j then (∫ z, f z z ∂μ) - (∫ z, Function.uncurry f z ∂μ.prod μ) else 0 := by
  let p : Fin n → Measure X := fun _ => μ
  by_cases e : i=j
  · subst j
    rw [if_pos rfl,add_comm _ (_ - _),sub_add_cancel]
    exact sample_eval (measurePreserving_eval p i) hd
  rw [if_neg e,add_zero]
  have h : MeasurePreserving (fun x : Fin n → X => (x i,x j)) (Measure.pi p) (μ.prod μ) := by
    refine ⟨by fun_prop,?_⟩
    have h' := (iIndepFun_pi (μ:=p) (X:=fun _ => id)
      (fun _ => aemeasurable_id)).indepFun e
    have he := h'.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable
    change (Measure.pi p).map (fun x => (x i,x j)) =
      ((Measure.pi p).map (fun x => x i)).prod ((Measure.pi p).map (fun x => x j)) at he
    rw [he,(measurePreserving_eval p i).map_eq,(measurePreserving_eval p j).map_eq]
  exact sample_eval h hi

theorem gram_integral_nonneg
    (hg : ∀ n : ℕ, ∀ x : Fin n → X, 0 ≤ ∑ i, ∑ j, f (x i) (x j)) :
    0 ≤ ∫ x, ∫ y, f x y ∂μ ∂μ := by
  rw [integral_integral hi]
  let I := ∫ z, Function.uncurry f z ∂μ.prod μ
  let D := ∫ z, f z z ∂μ
  have hl (n : ℕ) (hn : 0 < n) : 0 ≤ (n:ℝ) * I + (D-I) := by
    let p : Fin n → Measure X := fun _ => μ
    have ht : 0 ≤ ∫ x : Fin n → X, ∑ i, ∑ j, f (x i) (x j) ∂Measure.pi p :=
      integral_nonneg (hg n)
    have hr (i : Fin n) := integrable_finsetSum Finset.univ
      (fun j _ => (sample_term f hi hd i j).1)
    rw [integral_finsetSum _ (fun i _ => hr i)] at ht
    have he (i : Fin n) : (∫ x : Fin n → X, ∑ j, f (x i) (x j) ∂Measure.pi p) =
        (n:ℝ)*I + (D-I) := by
      rw [integral_finsetSum _ (fun j _ => (sample_term f hi hd i j).1)]
      simp_rw [fun j => (sample_term f hi hd i j).2]
      simp [Finset.sum_add_distrib,I,D]
    change 0 ≤ ∑ i : Fin n, (∫ x : Fin n → X, ∑ j, f (x i) (x j) ∂Measure.pi p) at ht
    rw [Finset.sum_congr rfl (fun i _ => he i)] at ht
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
    exact nonneg_of_mul_nonneg_right ht (by exact_mod_cast hn : (0:ℝ) < n)
  change 0 ≤ I
  by_contra! h
  obtain ⟨m,hm⟩ := exists_nat_gt ((D-I) / (-I))
  have hp := (div_lt_iff₀ (neg_pos.mpr h)).mp hm
  have hx := hl (m+1) (by omega)
  rw [Nat.cast_add,Nat.cast_one] at hx
  nlinarith

end
end Paper.Reflection
