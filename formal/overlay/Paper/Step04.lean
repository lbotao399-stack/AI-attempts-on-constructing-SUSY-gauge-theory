import Paper.Ward
import Paper.Wilson

/-! # Step 4: exact identities -/
namespace Paper
open Matrix Complex MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- **Step 4.** (1) The lattice integral of the target theorem is gauge invariant for every bounded measurable observable; the
gluino rotates with the gauge field.
(2) The rotation `λ → exp(iα γ₅(1-D)) λ` multiplies the massless integral at a fixed gauge field by `exp(iαν)`, for every
observable `A`, where `ν = Tr γ₅(1-D)` is the lattice index.
(3) Its infinitesimal form is `ν ⟨A⟩ = ⟨δA⟩`. The contact terms are explicit: `δ` replaces each `λ` in `A` in turn by `γ₅(1-D) λ`.
(4) `ν` is a multiple of four if the period is a multiple of `2B` and the plaquettes are closer to one than `ε`. Here `B` is any
sufficiently large number, and `ε` depends on `B` and not on the volume. -/
theorem step04 :
    (∀ {N : ℕ+} (β : ℝ) (c : SU2 → ℝ), IsCutoff c → ∀ (t : Lattice (N*2) → SU2) (O : GaugeField (N*2) → Grassmann N), Tame O →
      latticeIntegral β c (turned t O) = latticeIntegral β c O) ∧
    (∀ {N : ℕ+} (cut : Lattice N) (U : GaugeField N) (α : ℝ) (A : Grassmann N), Regular U →
      exp (I * α * latticeIndex cut U) * berezin (gaussian (onSpin chargeConj * overlap cut U) * A) =
        berezin (gaussian (onSpin chargeConj * overlap cut U) * subst (chiralRotation cut U α) A)) ∧
    (∀ {N : ℕ+} (cut : Lattice N) (U : GaugeField N) (A : Grassmann N), Regular U →
      latticeIndex cut U * berezin (gaussian (onSpin chargeConj * overlap cut U) * A) =
        berezin (gaussian (onSpin chargeConj * overlap cut U) * replaced (chiralGenerator cut U) A)) ∧
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ ε > (0:ℝ), ∀ (M : ℕ+) (cut : Lattice (M*2*B)) (U : GaugeField (M*2*B*2)),
      (∀ x i j, i ≠ j → ‖(plaquette U x i j).val - 1‖ ≤ ε) →
        Regular (fermionLinks U) ∧ ∃ k : ℤ, latticeIndex cut (fermionLinks U) = 4 * k := by
  refine ⟨fun {N} β c h t O tO => ?_,fun cut U α A h => ?_,fun cut U A h => chiral_ward cut U h A,index_multiple⟩
  · have e := fun O => lattice_value (N:=N) β c (wilsonFamily N β h) rfl O
    rw [← e,← e]
    exact lattice_invariant _ (wilsonFamily N β h) t O tO
  · have k := berezin_subst (chiralRotation cut U α) (gaussianOn (onSpin chargeConj*overlap cut U)*A)
    rw [map_mul,gaussian_subst,action_invariant cut U h,show det (chiralRotation cut U α)=_ from exp_diagonalize _ (generator_hermitian cut U h) _] at k
    exact k.symm
end Paper
