import ChargeLimit.PhysicalSpectrum

/-! Independent data for the target Wightman sector. No spectral
half-space or sign is assumed. In particular no previous invocation of
local separation or positive energy is needed in the implication. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace ChargeLimit.Physical

structure PreTheory (T : QuantumTheory) : Prop extends SectorBase T where
  vacuum_unit : ‖T.vacuum‖ = 1
  vacuum_unique : ∀ ψ, (∀ a, T.poincare a 1 ψ = ψ) → ∃ z : ℂ, ψ = z • T.vacuum
  antisymmetric : ∀ ρ σ α f ψ, T.field (.strength ρ σ α) f ψ = -T.field (.strength σ ρ α) f ψ
  analytic : ∀ {k} (l : Fin k → Paper.Field), DifferentiableOn ℂ (T.continued l) (tube k)
  boundary : ∀ {k} (l : Fin k → Paper.Field) (h : Fin k → Test),
    (∀ ε > 0, Integrable fun x : Fin k → X =>
      (∏ j, h j (x j)) * T.continued l (shifted ε x)) ∧
    Tendsto (fun ε => ∫ x : Fin k → X, (∏ j, h j (x j)) * T.continued l (shifted ε x)) (𝓝[>] 0)
      (𝓝 ⟪T.vacuum,T.word (List.ofFn fun j => (l j,h j)) ⟨T.vacuum,vacuum_mem⟩⟫_ℂ)

variable {T : QuantumTheory}

theorem prior_data (W : IsWightman T) : PreTheory T :=
  ⟨base W,W.vacuum_unit,W.vacuum_unique,W.antisymmetric,W.analytic,W.boundary⟩

theorem PreTheory.complete (W : PreTheory T) (hs : SpectrumCondition T) : IsWightman T where
  vacuum_unit := W.vacuum_unit
  vacuum_mem := W.vacuum_mem
  cyclic := W.cyclic
  linear := W.linear
  tempered := W.tempered
  adjoint := W.adjoint
  poincare_one := W.poincare_one
  poincare_mul := W.poincare_mul
  poincare_continuous := W.poincare_continuous
  poincare_domain := W.poincare_domain
  momentum_domain := W.momentum_domain
  spectrum := hs
  vacuum_invariant := W.vacuum_invariant
  vacuum_unique := W.vacuum_unique
  covariant := W.covariant
  local_ := W.local_
  antisymmetric := W.antisymmetric
  analytic := W.analytic
  boundary := W.boundary

end ChargeLimit.Physical
