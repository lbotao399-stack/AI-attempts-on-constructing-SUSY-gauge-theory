import TargetUniformOrder.Cutoff
import TargetUniformOrder.Scale

/-! A finite test set chosen before evaluating a linear form, given an upper bound on its total variation. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def supOrder : Orders := {(0,0)}
def buffered (s : Orders) := s ∪ extra supOrder

def unitTests (K : Set X) (s : Orders) : Set (TestSpace X) :=
  {f ∈ testsOn K | gauge (buffered s) f ≤ 1}

theorem first_order (s : Orders) : (0,0) ∈ buffered s :=
  Finset.mem_union_right _ (Finset.mem_insert_self _ _)

variable [FiniteDimensional ℝ X]

theorem panel_exists {K : Set X} (hK : IsCompact K) (s : Orders) {V : ℝ} (hV : 0 ≤ V) :
    ∃ F : Finset (TestSpace X), (∀ g ∈ F, g ∈ unitTests K s) ∧ ∀ f ∈ unitTests K s,
      ∃ g ∈ F, V * gauge supOrder (f - g) ≤ 1 := by
  classical
  obtain ⟨U,hU,hsub,hnet⟩ := finite_net hK (s := supOrder) (unitTests K s) (fun _ hf => hf.1)
    (fun f hf => (gauge_mono Finset.subset_union_right f).trans hf.2)
    (1/(V+1)) (by positivity)
  refine ⟨hU.toFinset,fun _ hg => hsub (hU.mem_toFinset.mp hg),fun f hf => ?_⟩
  obtain ⟨g,hg,hd⟩ := hnet f hf
  refine ⟨g,hU.mem_toFinset.mpr hg,?_⟩
  exact (mul_le_mul (by linarith : V ≤ V+1) hd (apply_nonneg _ _) (by positivity)).trans
    (mul_div_cancel₀ 1 (by positivity : V+1 ≠ 0)).le

def panel {K : Set X} (hK : IsCompact K) (s : Orders) {V : ℝ} (hV : 0 ≤ V) :=
  (panel_exists hK s hV).choose

end
end TargetReconstruction.UniformOrder
