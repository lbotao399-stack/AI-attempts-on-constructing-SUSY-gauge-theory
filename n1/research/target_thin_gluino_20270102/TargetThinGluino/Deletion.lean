import TargetThinGluino.Supported
import TargetThinRows.Raw

/-! An exact zero in the common-vacuum deletion interface. The summation index, masks and stencils can change with the cutoff. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinRows TargetThinNull

variable {ν : ℕ} {J : Type} [Fintype J]

def smear (a : Fin ν → J → Links (K m n) → ℂ) (i : Fin ν → J → Component (K m n))
    (v : Fin ν → J → Stencil (K m n)) (r : Fin ν) : Observable (K m n) :=
  ∑ j, weighted (a r j) (i r j) (v r j)

theorem no_debit (hc : IsCutoff c) (w : Word X.R)
    (a : Fin ν → J → Links (K m n) → ℂ) (i : Fin ν → J → Component (K m n))
    (v : Fin ν → J → Stencil (K m n))
    (ha : ∀ r j, Measurable (a r j)) (hb : ∀ r j, ∃ M, ∀ U, ‖a r j U‖ ≤ M)
    (hv : ∀ r j, ∀ u ∈ v r j, Tame u)
    (hs : ∀ r j U, a r j U ≠ 0 → notSeen X m n (i r j) w) (y b d : ℝ) :
    Deleted c β (smear a i v) (insertion X m n w) y 0 b d := by
  intro r
  have ht := fun j => tame_weighted (i r j) (v r j) (ha r j) (hb r j) (hv r j)
  refine ⟨tame_sum ht _, ?_, ?_⟩
  · rw [smear, finite_integral hc ht]
    exact Finset.sum_eq_zero fun j _ => weighted_vacuum hc _ _ _
  · have hW := insert_tame X m n w
    have z : latticeIntegral β c (smear a i v r * insertion X m n w) = 0 := by
      rw [smear, Finset.sum_mul, finite_integral hc
        (f := fun j => weighted (a r j) (i r j) (v r j) * insertion X m n w)
        (fun j => Tame.mul (ht j) hW)]
      exact Finset.sum_eq_zero fun j _ =>
        weighted_vanish hc _ _ _ _ fun U g => absent_wrapped (hs r j U g) U
    rw [z, norm_zero, discount, zero_mul, zero_mul]

theorem target_deletion (hc : IsCutoff c) (w : Word X.R)
    (a : Fin ν → J → Links (K m n) → ℂ) (i : Fin ν → J → Component (K m n))
    (v : Fin ν → J → Stencil (K m n))
    (ha : ∀ r j, Measurable (a r j)) (hb : ∀ r j, ∃ M, ∀ U, ‖a r j U‖ ≤ M)
    (hv : ∀ r j, ∀ u ∈ v r j, Tame u)
    (ht : ∀ e ∈ w, e.1 ∈ LinearMap.range X.b)
    (hd : 0 < p m) (hf : ∀ e ∈ w, ∀ y ∈ tsupport e.2, ∀ μ, |y μ| < p m / 2)
    (hs : ∀ r j U, a r j U ≠ 0 → ∀ e ∈ w, position (p m / K m n) (i r j).1 ∉ tsupport e.2)
    (y b d : ℝ) : Deleted c β (smear a i v) (insertion X m n w) y 0 b d := by
  refine no_debit hc w a i v ha hb hv ?_ _ _ _
  intro r j U hu
  apply target_wrapped _ _ _ _ _ ht
  intro e he parity
  by_contra h
  exact hs r j U hu e he (boxed _ hd _ _ (hf e he) parity h)

end
end TargetThinGluino

#print axioms TargetThinGluino.smear
#print axioms TargetThinGluino.no_debit
#print axioms TargetThinGluino.target_deletion
