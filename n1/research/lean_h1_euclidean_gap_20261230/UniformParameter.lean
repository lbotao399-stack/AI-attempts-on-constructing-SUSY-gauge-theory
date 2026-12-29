import LineClustering
import Mathlib.Topology.Baire.Lemmas

/-!
# Uniform continuity at the identity from a separable family of readings

This step uses pointwise continuity in the parameter and countable
approximation in the uniform distance. No continuity of a choice of
unitary implementers is required.
-/
noncomputable section
open Filter Topology Set
namespace XuGap

theorem uniform_parameter {X : Type*} (F : ℝ → X → ℂ)
    (T : ℝ → X → X) (G : ℕ → X → ℂ) (cont : ∀ x, Continuous fun u => F u x)
    (translate : ∀ a b x, F a (T b x) = F (a+b) x)
    (dense : ∀ u, ∀ ε : ℝ, 0 < ε → ∃ i, ∀ x, dist (F u x) (G i x) ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 0, ∀ x, dist (F u x) (F 0 x) < ε := by
  let A (i : ℕ) := {u : ℝ | ∀ x, dist (F u x) (G i x) ≤ ε/3}
  have closed (i) : IsClosed (A i) := by
    simp only [A,setOf_forall]
    exact isClosed_iInter fun x => isClosed_le ((cont x).dist continuous_const) continuous_const
  have cover : (⋃ i, A i) = univ := by
    refine eq_univ_of_forall fun u => ?_
    exact mem_iUnion.mpr (dense u (ε/3) (by positivity))
  obtain ⟨i,a,ha⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  have near : ∀ᶠ u in 𝓝 (0:ℝ), a+u ∈ A i := by
    have h : Tendsto (fun u : ℝ => a+u) (𝓝 0) (𝓝 a) := by
      simpa only [add_zero] using (continuous_const.add continuous_id : Continuous
        (fun u : ℝ => a+u)).tendsto 0
    exact h (mem_interior_iff_mem_nhds.mp ha)
  filter_upwards [near] with u hu x
  have h₀ : a ∈ A i := interior_subset ha
  have k := dist_triangle_right (F (a+u) (T (-a) x)) (F a (T (-a) x)) (G i (T (-a) x))
  have m := k.trans (add_le_add (hu _) (h₀ _))
  rw [translate, translate, add_neg_cancel, add_comm a u, add_neg_cancel_right] at m
  exact m.trans_lt (by linarith)

#print axioms XuGap.uniform_parameter
end XuGap
