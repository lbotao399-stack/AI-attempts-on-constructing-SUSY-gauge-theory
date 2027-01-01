import TargetVacuumContinuation.Selections

/-! An instance of the original Schedules.Estimates. All the nonanalytic inputs are read on the initial real schedules. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open TargetReconstruction.Energy Set
variable {P : Schedules} (H : Continuations P)

theorem estimates
    (R : 0 < P.R
)
    (lo : 0 ≤ P.lo
)
    (hi : P.hi ≤ P.R / 8
)
    (C₁ : 0 < P.C₁
)
    (space : P.lo + 4 * P.C₁ ≤ P.hi
)
    (cap : UniformCap H
)
    (twist : ∀ l i, ∀ δ ∈ Icc P.lo P.hi, ∀ ε > 0, ∀ᶠ N in atTop, (P.FP l i N δ).re ≤ (P.F l i N δ).re + ε
)
    (floor : ∃ A : ℝ, ∀ l i, ∀ᶠ N in atTop, ∃ y ∈ Icc P.lo P.hi, Real.exp (-(A * P.family.V (i * P.k))) ≤ (P.FP l (i * P.k) N y).re
)
    (rate : ∃ c > 0, ∃ D : ℝ, ∀ l i N, ∀ x ∈ Icc P.lo P.hi, ∀ y ∈ Icc P.lo P.hi, x ≤ y →
    c * (y - x) ≤ (P.b l i N y).re - (P.b l i N x).re ∧ (P.b l i N y).re - (P.b l i N x).re ≤ D * (y - x)
)
    (shift : ∀ l i N, ∀ δ ∈ Icc (P.lo + P.C₁) P.hi, ∃ δ' ∈ Icc (δ - P.C₁) δ, (P.b l (i + P.k) N δ).re = (P.b (l + 1) i (N + P.K) δ').re
)
    (sign : ∀ l, ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ δ ∈ Ioo P.lo P.hi, ∀ c, StrictMono c → ∀ H r e, (P.family.slice l).At δ i c H r e → H ≤ K → -e ≤ ε
)
    (weak : ∀ i, ∀ δ ∈ Icc P.lo P.hi, Tendsto (fun N => (P.b 0 i N δ).re) atTop atTop) :
    (continued H).Estimates := by
  refine ⟨R,lo,hi,C₁,space,(size_iff H).mpr cap,?_,?_,rate,shift,?_,weak⟩
  · intro l i δ hδ ε he
    filter_upwards [twist l i δ hδ ε he] with N hn
    rw [(real_readings H l i N hδ).1,(real_readings H l i N hδ).2]
    exact hn
  · obtain ⟨A,t⟩ := floor
    refine ⟨A,fun l i => ?_⟩
    filter_upwards [t l i] with N hn
    obtain ⟨y,hy,v⟩ := hn
    refine ⟨y,hy,?_⟩
    rw [(real_readings H l (i*(continued H).k) N hy).2]
    exact v
  · intro l K ε he
    filter_upwards [sign l K ε he] with i hi'
    intro δ hδ c hc d r e hq hk
    exact hi' δ hδ c hc d r e
      ((at_iff H l i c (Ioo_subset_Icc_self hδ) d r e).mp hq) hk

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.estimates
