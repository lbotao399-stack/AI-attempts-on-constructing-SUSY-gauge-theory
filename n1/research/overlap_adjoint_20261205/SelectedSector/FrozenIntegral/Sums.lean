import FrozenIntegral.Prefixes

/-! For one common probability measure take the joint output bound through the integral without multiplying the price by the number of outputs. -/
namespace XuGap.FrozenIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open OrderedLinks (turn regular successive)
open Filter Topology MeasureTheory
open scoped ENNReal
variable {m n : ℕ} {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {U : Ω → Config m → ℂ}
variable {Out : Type} [Fintype Out] {F : Ω → Out → Config m → ℂ}
    {p : ℕ → ℝ≥0∞} (ν) [IsProbabilityMeasure ν]

def values (F : Ω → Out → Config m → ℂ) (h : Fin n → Link m → Fin 3 → ℝ)
    (V : Config m) (ω : Ω) (i : Out) :=
  ENNReal.ofReal ‖successive 1 (F ω i) h V‖

def point (F : Ω → Out → Config m → ℂ) (p : ℕ → ℝ≥0∞) (n : ℕ)
    (h : Fin n → Link m → Fin 3 → ℝ) (Z : Config m) : Prop :=
  (n = 0 → ∀ i, Measurable (fun ω => F ω i Z)) ∧
  (∀ ω i, regular 1 (F ω i) h Z) ∧
  (∀ ω, ∑ i, values F h Z ω i ≤ p n) ∧ p n ≠ ⊤

def average (ν : Measure Ω) (F : Ω → Out → Config m → ℂ) (i : Out) :=
  mean ν (fun ω => F ω i)

variable (a : Along (point F p) h V)

omit [IsProbabilityMeasure ν] in
include a in
theorem admitted (i : Out) : Admitted (fun ω => F ω i) h V := by
  refine admit_of_along a (fun k => (p k).toReal) (fun _ _ c => c.1 rfl i) ?_
  intro k H Z e ω
  refine ⟨e.2.1 ω i,(ENNReal.ofReal_le_iff_le_toReal e.2.2.2).mp ?_⟩
  exact (Finset.single_le_sum (f:=values F H Z ω) (fun _ _ => bot_le) (Finset.mem_univ i)).trans
    (e.2.2.1 ω)

omit [IsProbabilityMeasure ν] in
theorem norm_mean {v : Ω → ℂ} (i : Integrable v ν) :
    ENNReal.ofReal ‖∫ ω, v ω ∂ν‖ ≤ ∫⁻ ω, ENNReal.ofReal ‖v ω‖ ∂ν := by
  rw [← ofReal_integral_eq_lintegral_ofReal i.norm (Eventually.of_forall fun _ => norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)

include a in
theorem sum_le :
    (∑ i, ENNReal.ofReal ‖successive 1 (average ν F i) h V‖) ≤
      ∫⁻ ω, ∑ i, values F h V ω i ∂ν := by
  have x := fun i => exchange ν (admitted a i)
  rw [lintegral_finsetSum _ (f:=fun i ω => values F h V ω i)
    (fun i _ => (x i).1.norm.ennreal_ofReal)]
  apply Finset.sum_le_sum
  intro i _
  rw [average,(x i).2.2.2]
  exact norm_mean ν (x i).2.1

theorem integrate_price {f : Ω → ℝ≥0∞} {b : ℝ≥0∞} (e : ∀ ω, f ω ≤ b) :
    (∫⁻ ω, f ω ∂ν) ≤ b :=
  calc (∫⁻ ω, f ω ∂ν) ≤ ∫⁻ _, b ∂ν := lintegral_mono e
       _ = b := by simp

include a in
theorem averaged_bound :
    ENNReal.ofReal (∑ i, ‖successive 1 (average ν F i) h V‖) ≤ p n := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  exact (sum_le ν a).trans (integrate_price ν (base a).2.2.1)

end
end XuGap.FrozenIntegral
#print axioms XuGap.FrozenIntegral.values
#print axioms XuGap.FrozenIntegral.point
#print axioms XuGap.FrozenIntegral.average
#print axioms XuGap.FrozenIntegral.admitted
#print axioms XuGap.FrozenIntegral.norm_mean
#print axioms XuGap.FrozenIntegral.sum_le
#print axioms XuGap.FrozenIntegral.integrate_price
#print axioms XuGap.FrozenIntegral.averaged_bound
