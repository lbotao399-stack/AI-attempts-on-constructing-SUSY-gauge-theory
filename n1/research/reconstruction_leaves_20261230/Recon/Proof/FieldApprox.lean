import Recon.Stmt.Tube
import LocalBounds.Cone

/-! # A field is continuous in the test function

`field_lim`: `φ_V(h_i) v → φ_V(h) v`, in each energy norm, when `h_i → h`. `exists_cut`: each test function is such a limit of functions with
compact support inside its support. For the steps from compact to all supports (`SwapLimit`, `FieldMoves`). -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.FieldNodes

open private compact_approx from LocalBounds.Cone

namespace Recon

/-- A test function is a limit of test functions with compact support inside its support. -/
theorem exists_cut (h : Test) : ∃ u : ℝ → Test, Tendsto u (𝓝[>] 0) (𝓝 h) ∧ ∀ t > 0, HasCompactSupport (u t) ∧ tsupport (u t) ⊆ tsupport h :=
  compact_approx h

section
variable {T : Theory} (L : FieldLaws T) (V : T.L) {ι : Type*} {l : Filter ι}
include L

/-- Convergence of the test functions, in each energy norm. -/
theorem field_lim_energy {u : ι → Test} {h : Test} (hu : Tendsto u l (𝓝 h)) (v : T.U.smooth) (k : ℕ) :
    Tendsto (fun i => (T.U.energy k (T.field V (u i) v) : T.H)) l (𝓝 (T.U.energy k (T.field V h v) : T.H)) := by
  obtain ⟨N, hN⟩ := L.field_bound V
  obtain ⟨C, s, b⟩ := hN k
  have q : Tendsto (fun i => s.sup (schwartzSeminormFamily ℂ E4 ℂ) (u i - h)) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [((schwartz_withSeminorms ℂ E4 ℂ).tendsto_nhds' u h).mp hu s ε hε] with i hi
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (apply_nonneg _ _)]
  have z : Tendsto (fun i => C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) (u i - h) * ‖(T.U.energy (k + N) v : T.H)‖) l (𝓝 0) := by
    simpa using (q.const_mul C).mul_const ‖(T.U.energy (k + N) v : T.H)‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => (le_of_eq ?_).trans (b (u i - h) v)) z
  rw [map_sub, LinearMap.sub_apply, map_sub]; rfl

/-- **`φ_V(h_i) v → φ_V(h) v` when `h_i → h`.** -/
theorem field_lim {u : ι → Test} {h : Test} (hu : Tendsto u l (𝓝 h)) (v : T.U.smooth) :
    Tendsto (fun i => (T.field V (u i) v : T.H)) l (𝓝 (T.field V h v : T.H)) := by
  simpa [PoincareRep.energy] using field_lim_energy L V hu v 0

/-- A field takes convergence in each energy norm to convergence in each energy norm. -/
theorem field_lim_vector (h : Test) {x : ι → T.U.smooth} {y : T.U.smooth}
    (hx : ∀ k, Tendsto (fun i => (T.U.energy k (x i) : T.H)) l (𝓝 (T.U.energy k y : T.H))) (k : ℕ) :
    Tendsto (fun i => (T.U.energy k (T.field V h (x i)) : T.H)) l (𝓝 (T.U.energy k (T.field V h y) : T.H)) := by
  obtain ⟨N, hN⟩ := L.field_bound V
  obtain ⟨C, s, b⟩ := hN k
  have z := (tendsto_iff_norm_sub_tendsto_zero.mp (hx (k + N))).const_mul (C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h)
  rw [mul_zero] at z
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) z
  have := b h (x i - y)
  simp only [map_sub] at this
  exact this

/-- The approximation of `exists_cut` for a field. -/
theorem exists_field_cut (h : Test) : ∃ u : ℝ → Test, (∀ t > 0, HasCompactSupport (u t) ∧ tsupport (u t) ⊆ tsupport h) ∧
    ∀ v, Tendsto (fun t => (T.field V (u t) v : T.H)) (𝓝[>] 0) (𝓝 (T.field V h v : T.H)) := by
  obtain ⟨u, hu, c⟩ := exists_cut h
  exact ⟨u, c, field_lim L V hu⟩

end

end Recon
