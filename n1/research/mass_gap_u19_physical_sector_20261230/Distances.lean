import PhysicalSector.Scaling
import PhysicalSector.Reflection
import LatticeDag.FieldNodes

/-! The two ordinary mixed inputs for the running test, before sector
selection. The time offset of the reflected pair is measured in units
of its own separation, even for the much shorter fourth pair. -/

noncomputable section
open Filter MeasureTheory GoT LatticeGap LatticeDag.FieldNodes
open scoped Topology
namespace PhysicalSector

def positions (x y : ℝ) : Fin 2 → E4 := ![timePoint x, timePoint y]

def apart (t : ℕ) (x y : ℝ) : Fin 2 → E4 :=
  positions (((t : ℝ)+1)*(y-x)) (((t : ℝ)+2)*(y-x))

theorem positions_ordered {x y : ℝ} (h : x < y) :
    ∀ i j, i < j → positions x y i 0 < positions x y j 0 := by
  intro i j ij
  have a : i = 0 := by omega
  have b : j = 1 := by omega
  simpa [a, b, positions, timePoint] using h

theorem apart_ordered {x y : ℝ} (h : x < y) (t : ℕ) :
    (∀ i j, i < j → apart t x y i 0 < apart t x y j 0) ∧ ∀ j, 0 < apart t x y j 0 := by
  have a := sub_pos.mpr h
  refine ⟨positions_ordered (by linarith), fun j => ?_⟩
  fin_cases j <;> simp [apart, positions, timePoint] <;> positivity

theorem apart_eq (x y : ℝ) (t : ℕ) :
    euclid (apart t x y) = fun j μ => euclid (positions x y) j μ +
      if μ = 0 then ((((t : ℝ)+1)*(y-x)-x : ℝ) : ℂ) * Complex.I else 0 := by
  funext j μ
  by_cases e : μ = 0
  · subst μ
    fin_cases j <;> simp [euclid, apart, positions, timePoint] <;> ring
  · fin_cases j <;> simp [euclid, apart, positions, timePoint, e]

def MixedRunning (P : Points) (σ : Label → Label) : Prop :=
  ∃ (V : Fin 6 → Label) (r s : ℕ → ℝ) (M : Matrix (Fin 6) (Fin 6) ℂ),
    (∀ p, V p ∈ Label.dim 6) ∧
    (∀ n, 0 < r n ∧ r n < 1) ∧ (∀ n, 0 < s n ∧ s n < 1) ∧
    Tendsto r atTop (𝓝 0) ∧ Tendsto s atTop (𝓝 0) ∧
    Tendsto (fun n => Real.log (1 / r n) / Real.log (1 / s n)) atTop (𝓝 (1 / 2)) ∧
    M.det ≠ 0 ∧ (∀ b, twoFour b * M = M * twoFour b) ∧ ∀ (i : Fin 4) (p q : Fin 6),
    let x := fun n => firstTime (r n) i
    let y := fun n => lastTime (r n) (s n) i
    let z := fun n => leg (distance (r n) (s n) i) p * leg (distance (r n) (s n) i) q
    let B := ![V p, V q]
    Tendsto (fun n => z n * P 2 (positions (x n) (y n)) B) atTop (𝓝 (target M i p q)) ∧
    ∃ b : ℕ → ℝ, (∀ t, Tendsto (fun n => ‖z n‖^2 *
      (P 4 (reflected Zero.refl (apart t (x n) (y n))) (reflected σ B)).re) atTop (𝓝 (b t))) ∧
      Tendsto b atTop (𝓝 (‖target M i p q‖^2))

#print axioms PhysicalSector.positions
#print axioms PhysicalSector.apart
#print axioms PhysicalSector.positions_ordered
#print axioms PhysicalSector.apart_ordered
#print axioms PhysicalSector.apart_eq
#print axioms PhysicalSector.MixedRunning
end PhysicalSector
