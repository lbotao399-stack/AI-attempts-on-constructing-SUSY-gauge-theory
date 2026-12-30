import MassLift.Half
import MassLift.Mesh

/-! Transfer of positivity for each finite linear combination. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}
variable {n : ℕ}

def form (A : ℕ → Fin n → Fin n → ℂ) (c : Fin n → ℂ) (N : ℕ) : ℂ :=
  ∑ j, ∑ k, star (c j) * c k * A N j k

def real_positive (a : ℕ → ℂ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, ∃ t : ℝ, 0 ≤ t ∧ ‖a N - t‖ ≤ η

theorem form_error {A B : ℕ → Fin n → Fin n → ℂ}
    (h : ∀ j k, Tendsto (fun N => A N j k - B N j k) atTop (𝓝 0))
    (c : Fin n → ℂ) :
    Tendsto (fun N => form A c N - form B c N) atTop (𝓝 0) := by
  have hh : ∀ j k, Tendsto (fun N => star (c j) * c k * (A N j k - B N j k))
      atTop (𝓝 0) := fun j k => by simpa using (h j k).const_mul (star (c j) * c k)
  simpa [form, mul_sub, Finset.sum_sub_distrib] using
    (tendsto_finset_sum Finset.univ fun j _ =>
      tendsto_finset_sum Finset.univ fun k _ => hh j k)

theorem real_positive.stable {a b : ℕ → ℂ} (ha : real_positive a)
    (h : Tendsto (fun N => a N - b N) atTop (𝓝 0)) :
    real_positive b := by
  intro η hη
  filter_upwards [ha (η/2) (by positivity), (Metric.tendsto_nhds.1 h _ (half_pos hη))]
    with N hp he
  obtain ⟨t,ht,hb⟩ := hp
  rw [dist_zero_right, norm_sub_rev] at he
  refine ⟨t,ht,?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub (b N) (a N) (t : ℂ)).trans (by linarith)

/-- Link reflection on a common lift in coordinates relative to the plane.
The translated reversed product includes the original spin reflection. -/
def LinkForm (D : Notes tr) (i : ℕ) (Z : ℕ → Word → ℂ) : Prop :=
  ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (n : ℕ) (w : Fin n → Word),
    (∀ j, upperHalf D i μ δ (w j)) → ∀ c : Fin n → ℂ,
    real_positive (form (fun N j k =>
      Z N ((reflW D.θ μ (w j) ++ w k).map (shiftM (plane D μ)))) c)

#print axioms MassLift.form
#print axioms MassLift.real_positive
#print axioms MassLift.form_error
#print axioms MassLift.real_positive.stable
#print axioms MassLift.LinkForm

end MassLift
end
