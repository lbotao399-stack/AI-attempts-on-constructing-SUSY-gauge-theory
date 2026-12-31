import TargetShortDistance.Profile

/-! Two projections of the pinned ShortDistance statement, kept in their original order. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

def PairClaim (o : Ops V) (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V) : Prop :=
  ∃ (r : ℕ → ℝ) (f g : Test) (f' g' : ℕ → Test) (c : ℂ), (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧ Separated f g ∧ (∀ x, f (flip x) = conj (g x)) ∧ ∫ x, g x ≠ 0 ∧
    (∀ n x, f' n (r n • x) = f x) ∧ (∀ n x, g' n (r n • x) = g x) ∧ c ≠ 0 ∧
    Settles o G (fun n => [((((r n)⁻¹ ^ 2 * Real.log (r n) ^ 2 : ℝ) : ℂ) • j (unit (.bilinear false)), f' n), (j (unit (.bilinear true)), g' n)]) c

def WickClaim (o : Ops V) (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V) : Prop :=
  ∃ (v : ℕ → Fin 4 → Field → ℂ) (f : ℕ → Fin 4 → Test) (a : ℂ) (b : Fin 4 → Fin 4 → ℂ), (∀ n i l, v n i l ≠ 0 → l.fermionic) ∧ (∀ n i k, i < k → Separated (f n i) (f n k)) ∧
    Settles o G (fun n => List.ofFn fun i => (j (v n i), f n i)) a ∧ (∀ i k, i < k → Settles o G (fun n => [(j (v n i), f n i), (j (v n k), f n k)]) (b i k)) ∧
    a ≠ b 0 1 * b 2 3 - b 0 2 * b 1 3 + b 0 3 * b 1 2

theorem clauses : ShortDistance o G j ↔ PairClaim o G j ∧ WickClaim o G j :=
  ⟨fun h => ⟨h.bilinear,h.wick⟩,fun h => ⟨h.1,h.2⟩⟩

end
end TargetReconstruction.ShortTest
