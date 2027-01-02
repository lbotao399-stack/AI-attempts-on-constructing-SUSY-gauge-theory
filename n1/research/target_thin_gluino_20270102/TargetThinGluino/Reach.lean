import TargetThinGluino.Torus
import TargetThinGluino.Finite
import TargetThinGluino.AbsentOps

/-! Finite microscopic reach survives wrapping, colour identification and arbitrary linear combinations in a fixed span. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetReconstruction BareReading

theorem shift_bound (x : Lattice N) (z : Point) :
    distance (offset x z) x ≤ Finset.univ.sup fun μ => (z μ).natAbs := by
  apply Finset.sup_le
  intro μ h
  refine le_trans ?_ (Finset.le_sup (f := fun ν => (z ν).natAbs) h)
  apply ZMod.natAbs_min_of_le_div_two N.val
  · simp [offset]
  · apply ZMod.natAbs_valMinAbs_le

def near (r : ℕ) (v : Bare) : Prop :=
  ∀ (k : ℕ+) (x : Lattice k) (i : Component k), r < distance i.1 x →
    ∀ U, absent i (bareField x U v)

theorem finite_reach (v : Bare) : ∃ r, near r v := by
  obtain ⟨S,h⟩ := live_at v
  let b (q : Point × Fin 3) := Finset.univ.sup fun μ => (q.1 μ).natAbs
  refine ⟨S.sup b, ?_⟩
  intro k x i hdist
  apply h
  intro q hq heq _
  exact hdist.not_ge (heq ▸ (shift_bound x q.1).trans (Finset.le_sup (f := b) hq))

theorem near_add {r : ℕ} {u v : Bare} (a : near r u) (b : near r v) : near r (u + v) := by
  intro k x i h U
  change absent i (seenGluinos x (u.val (seenLinks x U) + v.val (seenLinks x U)))
  rw [map_add]
  exact (a k x i h U).add (b k x i h U)

theorem near_smul {r : ℕ} {v : Bare} (a : ℂ) (b : near r v) : near r (a • v) := by
  intro k x i h U
  change absent i (seenGluinos x (a • v.val (seenLinks x U)))
  rw [map_smul]
  exact (b k x i h U).smul a

theorem span_reach (S : Finset Bare) :
    ∃ r, ∀ v ∈ Submodule.span ℂ (S : Set Bare), near r v := by
  choose b hb using finite_reach
  refine ⟨S.sup b, ?_⟩
  intro v h
  induction h using Submodule.span_induction with
  | mem y hy =>
    intro k x i hr U
    exact hb y k x i (lt_of_le_of_lt (Finset.le_sup (f := b) hy) hr) U
  | zero =>
    intro k x i _ _
    change absent i (seenGluinos x 0)
    rw [map_zero]
    exact absent_zero i
  | add _ _ _ _ e g => exact near_add e g
  | smul a _ _ e => exact near_smul a e

end
end TargetThinGluino

#print axioms TargetThinGluino.shift_bound
#print axioms TargetThinGluino.near
#print axioms TargetThinGluino.finite_reach
#print axioms TargetThinGluino.near_add
#print axioms TargetThinGluino.near_smul
#print axioms TargetThinGluino.span_reach
