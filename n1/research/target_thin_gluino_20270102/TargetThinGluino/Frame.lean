import TargetThinGluino.Reach
import TargetBareDifferences.Family

/-! A fixed finite-dimensional space of bare outputs may carry unbounded cutoff-dependent coefficients. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetReconstruction BareReading

def framed (f : ℕ → ℕ → Bare) : Prop :=
  ∃ M : Submodule ℂ Bare, M.FG ∧ ∀ m n, f m n ∈ M

theorem framed.const (v : Bare) : framed (fun _ _ => v) :=
  ⟨_, Submodule.fg_span_singleton v, fun _ _ =>
    Submodule.subset_span (Set.mem_singleton v)⟩

theorem framed.add {f g : ℕ → ℕ → Bare} (h : framed f) (k : framed g) :
    framed (fun m n => f m n + g m n) := by
  obtain ⟨M,a,e⟩ := h
  obtain ⟨S,b,l⟩ := k
  exact ⟨_, a.sup b, fun m n => Submodule.mem_sup.mpr
    ⟨_, e m n, _, l m n, rfl⟩⟩

theorem framed.smul {f : ℕ → ℕ → Bare} (h : framed f) (c : ℕ → ℕ → ℂ) :
    framed (fun m n => c m n • f m n) := by
  obtain ⟨M,a,e⟩ := h
  exact ⟨M,a,fun m n => M.smul_mem _ (e m n)⟩

theorem framed.post {f : ℕ → ℕ → Bare} (h : framed f) (L : Bare →ₗ[ℂ] Bare) :
    framed (fun m n => L (f m n)) := by
  obtain ⟨M,a,e⟩ := h
  exact ⟨M.map L, a.map L, fun m n => ⟨_,e m n,rfl⟩⟩

theorem framed.sum {I : Type} (s : Finset I) (f : I → ℕ → ℕ → Bare)
    (h : ∀ j, framed (f j)) : framed (fun m n => ∑ j ∈ s, f j m n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact framed.const 0
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

theorem framed.reach {f : ℕ → ℕ → Bare} (h : framed f) :
    ∃ r, ∀ m n, near r (f m n) := by
  obtain ⟨M,⟨S,a⟩,k⟩ := h
  obtain ⟨r,g⟩ := span_reach S
  exact ⟨r,fun m n => g _ (by rw [a]; exact k m n)⟩

end
end TargetThinGluino

#print axioms TargetThinGluino.framed
#print axioms TargetThinGluino.framed.const
#print axioms TargetThinGluino.framed.add
#print axioms TargetThinGluino.framed.smul
#print axioms TargetThinGluino.framed.post
#print axioms TargetThinGluino.framed.sum
#print axioms TargetThinGluino.framed.reach
