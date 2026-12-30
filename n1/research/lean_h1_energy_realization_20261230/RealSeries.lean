import RealSupport

/-!
# Summability in orthogonal energy windows
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

open Ward Energy
variable {T : Theory} {ι : Type} {ν : Measure ℝ} [IsFiniteMeasure ν]

omit [IsFiniteMeasure ν] in
theorem on_window {b : Base T} {s : Set ℝ} (hs : MeasurableSet s)
    {x : T.H} (h : marginal b x = ν.restrict s) : proj b s x = x := by
  apply proj_fix b hs
  rw [h, Measure.restrict_apply hs.compl]
  simp

theorem summable {b : Base T} {s : ι → Set ℝ} (m : ∀ i, MeasurableSet (s i))
    (d : ∀ ⦃i j⦄, i ≠ j → Disjoint (s i) (s j))
    {x : ι → T.H} (law : ∀ i, marginal b (x i) = ν.restrict (s i)) :
    Summable x := by
  let G := fun i => LinearMap.range (proj b (s i)).toLinearMap
  have h : OrthogonalFamily ℂ (fun i => G i) (fun i => (G i).subtypeₗᵢ) := by
    intro i j e v w
    obtain ⟨y,hy⟩ := v.2
    obtain ⟨z,hz⟩ := w.2
    change ⟪(v : T.H),(w : T.H)⟫_ℂ = 0
    rw [← hy,← hz]
    exact window_ortho b (m i) (m j) (d e) y z
  let u : ∀ i, G i := fun i => ⟨x i, x i, on_window (m i) (law i)⟩
  refine (h.summable_iff_norm_sq_summable u).mpr ?_
  have p : (∑' i, ν (s i)) ≠ ∞ := by
    exact ne_of_lt ((tsum_meas_le_meas_iUnion_of_disjoint ν m d).trans_lt (measure_lt_top _ _))
  have eq (i : ι) : ‖u i‖^2 = (ν (s i)).toReal := by
    change ‖x i‖^2 = _
    rw [norm_mass b, law i,Measure.restrict_apply_univ]
  simp_rw [eq]
  exact ENNReal.summable_toReal p

#print axioms GoT.Realization.on_window
#print axioms GoT.Realization.summable
end GoT.Realization
