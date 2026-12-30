import SelectedSector.TimeMargin
import SelectedSector.InnerScale

/-! Each spin component is a positive-time test on the original antiperiodic lattice. Apply reflection before either limit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit
open scoped ContDiff

variable {P : CurrentProfile} {u : ℝ} (T : CurrentTest P)

variable {tr : Trajectory} {D : Notes tr} {i : ℕ} (U : TimeCurrent D)

theorem current_inside (hu : 2 ≤ u) (room : 4*u^5 ≤ tr.side i)
    (k : ℕ) (α : Fin 2) (s : Fin 4 × Fin U.count) :
    let hp : 0 < u := by linarith
    let δ := (u^4)⁻¹ / 2
    let w := U.word (T.mark hp k) α s
    (∀ z ∈ w, z.1 ∈ D.G) ∧ Inside tr i δ w ∧
      (∀ z ∈ w, ∀ x ∈ tsupport z.2, δ ≤ x 0) ∧ w.Pairwise (Sep δ) := by
  intro hp δ w
  have r := current_time_small hu
  have large : 1 ≤ u^5 := one_le_pow₀ (by linarith)
  simp only [w,TimeCurrent.word,Inside,List.mem_singleton,forall_eq,List.pairwise_singleton,
    and_true]
  refine ⟨U.member α s.2,fun x hx μ => ?_,fun _ hx => (T.support hp k _ hx).1⟩
  refine ((T.support hp k _ hx).2 μ).trans ?_
  unfold δ
  linarith only [r,room,large]

theorem TimeCurrent.positive (hu : 2 ≤ u) (room : 4*u^5 ≤ tr.side i)
    (rp : positivePlane D i) (k : ℕ) {η : ℝ} (he : 0 < η) :
    let hp : 0 < u := by linarith
    let f := T.mark hp k
    ∀ᶠ N in atTop, -η ≤ pulseForm (fun j l => U.trace i N (f j) (f l)) := by
  intro hp f
  have h (α : Fin 2) := rp.test (show 0 < (u^4)⁻¹ / 2 by positivity)
    (U.word f α) (U.weight α) (current_inside T U hu room k α) (half_pos he)
  filter_upwards [h 0,h 1] with N a b
  rw [U.expand] at a b
  simp only [TimeCurrent.trace,Fin.sum_univ_two,pulseForm,mul_add,Finset.sum_add_distrib]
  exact (show -η = -(η/2) + -(η/2) by ring).trans_le (add_le_add a b)

#print axioms XuGap.SelectedSector.current_inside
#print axioms XuGap.SelectedSector.TimeCurrent.positive
end XuGap.SelectedSector
