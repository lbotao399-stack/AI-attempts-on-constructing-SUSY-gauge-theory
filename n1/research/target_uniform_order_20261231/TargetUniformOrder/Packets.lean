import TargetUniformOrder.Atlas
import TargetUniformOrder.Regulator
import TargetUniformOrder.LocalIntegral
import TargetUniformOrder.Panel

/-! Finite stage requirements on a single regulator, with a single prior choice of bounds for all stages. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

abbrev Window := Σ k, (Fin k → Paper.Field) × ℕ

theorem windows_exist : ∃ W : ℕ → Window, Function.Surjective W := by
  letI : Nonempty Window := ⟨⟨0,Fin.elim0,0⟩⟩
  exact exists_surjective_nat Window

def windows := windows_exist.choose
theorem all_windows : Function.Surjective windows := windows_exist.choose_spec

structure Budget where
  order : Orders
  C : ℝ
  nonneg : 0 ≤ C

def small (R : Regulator) (M : ℕ) : Prop :=
  dist R.mesh 0 < 1 / ((M : ℝ) + 1) ∧ M ≤ R.beta ∧ M ≤ (R.size : ℝ) * R.mesh

def boundedAt (Q : Atlas) (c : SU2 → ℝ) (R : Regulator)
    (B : Window → Budget) (w : Window) : Prop :=
  ∀ g ∈ panel (Q.compact w.1 w.2.2) (B w).order (R.cost_nonneg c w.2.1),
    ‖R.form c w.2.1 g‖ ≤ (B w).C

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def accurate (Q : Atlas) (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (c : SU2 → ℝ) (R : Regulator) (w : Window) (M i : ℕ) : Prop :=
  ‖R.form c w.2.1 (Q.test w.1 w.2.2 i) - target G j w.2.1 (Q.test w.1 w.2.2 i)‖ <
    1 / ((M : ℝ) + 1)

def Stage (Q : Atlas) (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (c : SU2 → ℝ) (B : Window → Budget) (M : ℕ) (R : Regulator) : Prop :=
  small R M ∧ ∀ u ≤ M, boundedAt Q c R B (windows u) ∧
    ∀ i ≤ M, accurate Q G j c R (windows u) M i

def Feasible (Q : Atlas) (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (c : SU2 → ℝ) : Prop :=
  ∃ B : Window → Budget, ∀ M, ∃ R, Stage Q G j c B M R

def repertoire (Q : Atlas) (k : ℕ) : Set (TestSpace (Sites k)) :=
  (⋃ r, range (Q.test k r)) ∪
    ⋃ (r : ℕ) (s : Orders) (M : ℕ),
      (panel (Q.compact k r) s (Nat.cast_nonneg M : (0:ℝ) ≤ M) : Set (TestSpace (Sites k)))

theorem repertoire_countable (Q : Atlas) (k : ℕ) : (repertoire Q k).Countable :=
  (countable_iUnion fun _ => countable_range _).union
    (countable_iUnion fun _ => countable_iUnion fun _ => countable_iUnion fun _ =>
      (Finset.finite_toSet _).countable)

theorem panel_subset (Q : Atlas) (c : SU2 → ℝ) (R : Regulator)
    {k : ℕ} (l : Fin k → Paper.Field) (r : ℕ) (s : Orders) :
    (panel (Q.compact k r) s (R.cost_nonneg c l) : Set (TestSpace (Sites k))) ⊆
      repertoire Q k :=
  fun _ hg => Or.inr (mem_iUnion.mpr ⟨r,mem_iUnion.mpr ⟨s,
    mem_iUnion.mpr ⟨R.capacity c l,hg⟩⟩⟩)

end
end TargetReconstruction.UniformOrder
