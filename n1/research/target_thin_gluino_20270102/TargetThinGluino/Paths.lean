import TargetThinGluino.Orbit
import TargetBareSeeds.Pieces

/-! The actual coding of arbitrarily high differences only uses finitely many paths for a fixed input. Their list is independent of both limiting indices. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetReconstruction BareReading

open TargetBareDifferences TargetBareClover
variable {F : Seeds}

open TargetBareSeeds (piece live active)

theorem jets_span (h : localSpan F) (r : ℕ → ℕ → ℝ) (w : TargetBareDifferences.Path)
    (v : Bare) : framed (fun m n => jets (r m n) (F m n) w v) := by
  induction w with
  | nil => exact h v
  | cons a w ih =>
    simp only [jets, LinearMap.comp_apply, centred, LinearMap.smul_apply]
    exact (ih.post (slide (disp a) - slide (-disp a))).smul _

theorem family_span (h : localSpan F) (p : ℕ → ℝ) (K : ℕ → ℕ → ℕ+) :
    localSpan (family p K F) := by
  intro v
  let r (m n : ℕ) : ℝ := K m n / (2 * p m)
  let A := fun (s : TargetBareDifferences.Path) (m n : ℕ) =>
    jets (r m n) (orbit (F m n)) s (piece v s)
  have e : (fun m n => family p K F m n v) = fun m n => ∑ s ∈ live v, A s m n := by
    funext m n
    change ∑ᶠ s, A s m n = _
    apply finsum_eq_sum_of_support_subset
    intro s hs
    apply (active v s).mpr
    intro h0
    exact hs (by simp only [A,h0,map_zero])
  rw [e]
  exact framed.sum _ A fun s => jets_span (orbit_span h) r s (piece v s)

theorem family_reach (h : localSpan F) (p : ℕ → ℝ) (K : ℕ → ℕ → ℕ+) (v : Bare) :
    ∃ r, ∀ m n, near r (family p K F m n v) :=
  (family_span h p K v).reach

end
end TargetThinGluino

#print axioms TargetThinGluino.jets_span
#print axioms TargetThinGluino.family_span
#print axioms TargetThinGluino.family_reach
