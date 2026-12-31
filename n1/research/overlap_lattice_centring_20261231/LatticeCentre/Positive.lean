import LatticeCentre.Geometry
import LatticeDag.Shift

/-! Move an entire small support into the interior of the positive cell.
The shift of the reflected test is the reflection of the same grid shift. -/

noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set GoT LatticeGap LatticeDag LatticeDag.BoundsSplit

namespace LatticeCentre

variable {tr : Trajectory} {D : Notes tr}

def reverseCoord (μ : Fin 4) (q : Fin 4 → ℤ) (ν : Fin 4) : ℤ :=
  if ν = μ then -(q ν) else q ν

theorem refl_shift (D : Notes tr) (f : Test) (μ : Fin 4) (q : Fin 4 → ℤ) :
    reflT μ (shiftT (gridVec D q) f) = shiftT (gridVec D (reverseCoord μ q)) (reflT μ f) := by
  have move : gridVec D (reverseCoord μ q) = BoundsSplit.flip μ (gridVec D q) := by
    ext ν
    rw [flip_apply]
    change D.a₀ * (reverseCoord μ q ν : ℝ) =
      if ν = μ then -(D.a₀ * (q ν : ℝ)) else D.a₀ * (q ν : ℝ)
    simp only [reverseCoord]; split_ifs <;> simp
  apply SchwartzMap.ext
  intro x
  change star (f (BoundsSplit.flip μ x - gridVec D q)) = star (f (BoundsSplit.flip μ (x - gridVec D (reverseCoord μ q))))
  rw [move, map_sub (BoundsSplit.flip μ), flip_flip]

theorem refl_in {f : Test} {i : ℕ} {δ : ℝ} {V : Label} (h : Inside tr i δ [(V, f)])
    (μ : Fin 4) (W : Label) : Inside tr i δ [(W, reflT μ f)] := by
  intro p hp x hx ν
  obtain rfl := List.mem_singleton.mp hp
  have e := h _ List.mem_cons_self _ (reflT_supp hx) ν
  rw [flip_apply] at e
  split at e <;> simpa using e

theorem to_positive (g : Grid D) :
    ∀ᶠ i in atTop, ∀ (x : E4) (f : Test), tsupport f ⊆ Metric.closedBall x 2 →
      ∃ q : Fin 4 → ℤ, ∀ y ∈ tsupport (shiftT (gridVec D q) f), ∀ μ,
        1 ≤ y μ ∧ |y μ| ≤ tr.side i / 2 - 1 := by
  obtain ⟨m, h, _⟩ := g.cells (3 + 2 * D.a₀)
  filter_upwards [tr.side_lim.eventually_ge_atTop (2 * (3 + 2 * D.a₀ + m * D.a₀))] with i hi x f hf
  obtain ⟨S, hs⟩ := pick g.pos ‖x‖
  obtain ⟨q, _, near⟩ := hs x (fun μ => PiLp.norm_apply_le x μ)
  refine ⟨fun μ => q μ + m, fun y hy μ => ?_⟩
  have b : |x μ + D.a₀ * (q μ : ℝ)| ≤ 2 * D.a₀ := by
    rw [dist_zero_right] at near
    exact (PiLp.norm_apply_le (x + offset D.a₀ q) μ).trans near
  have t := Metric.mem_closedBall.mp (hf (shiftT_supp hy))
  rw [dist_eq_norm] at t
  have a := (PiLp.norm_apply_le _ μ).trans t
  change |y μ - D.a₀ * ((q μ + (m : ℤ) : ℤ) : ℝ) - x μ| ≤ 2 at a
  push_cast at a
  rw [abs_le] at a b
  rw [abs_le]
  constructor
  · linarith
  · constructor <;> linarith

end LatticeCentre

#print axioms LatticeCentre.refl_shift
#print axioms LatticeCentre.refl_in
#print axioms LatticeCentre.to_positive
