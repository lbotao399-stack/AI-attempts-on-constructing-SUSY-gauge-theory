import ScalarNet
import SimpleBound

/-!
# Characterization of integration against a vector measure

The estimate tests all simple approximants, even on nonmeasurable
sets (where both vector measures vanish). Different upper budgets
cannot change the answer.
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace E07.Review
variable {W V : Type} [MeasurableSpace W] [NormedAddCommGroup V]


variable [NormedSpace ℂ V] {m g k : VectorMeasure W V} {f : W → ℂ} {b c : ℝ}

def HasWeight (m : VectorMeasure W V) (f : W → ℂ) (g : VectorMeasure W V)
    (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ∀ s : SimpleFunc W ℂ, (∀ w, ‖f w - s w‖ ≤ ε) →
    ∀ E, dist (g E) (simpleAction m s E) ≤ ε*b

theorem HasWeight.simple (h : VariationBound m b) (s : SimpleFunc W ℂ) :
    HasWeight m s (simpleAction m s) b :=
  fun _ he t ht => h.simple_dist s t he ht

theorem HasWeight.unique (hg : HasWeight m f g b) (hk : HasWeight m f k c)
    (hf : Measurable f) {M : ℝ} (h : ∀ w, ‖f w‖ ≤ M) : g = k := by
  ext E
  have near (ε : ℝ) (he : 0 < ε) : dist (g E) (k E) ≤ ε*b + ε*c := by
    obtain ⟨s,_,d⟩ := simple_net hf h he
    exact (dist_triangle_right _ _ (simpleAction m s E)).trans
      (add_le_add (hg _ he.le s (fun w => (d w).le) E)
        (hk _ he.le s (fun w => (d w).le) E))
  have l : Tendsto (fun ε : ℝ => ε*b + ε*c) (𝓝[>] 0) (𝓝 0) := by
    have id0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (id0.mul_const b).add (id0.mul_const c)
  exact dist_le_zero.mp (ge_of_tendsto l (eventually_mem_nhdsWithin.mono fun ε he =>
    near ε he))

#print axioms E07.Review.HasWeight
#print axioms E07.Review.HasWeight.simple
#print axioms E07.Review.HasWeight.unique
end E07.Review
