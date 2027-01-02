import TargetThinGluino.Period

/-! Separation is measured between full lifted supports in the original torus predicate. The bound applies to every pair of summands with nonzero wrapped coefficients. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetReconstruction
open scoped SchwartzMap
def splitSupport (d δ : ℝ) (f g : Test) : Prop :=
  ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, ∀ l : Fin 4 → ℤ,
    δ ≤ ‖x - y - d • winding l‖

theorem splitSupport.symm {d δ : ℝ} {f g : Test} (h : splitSupport d δ f g) :
    splitSupport d δ g f := by
  intro x hx y hy l
  have e : winding (-l) = -winding l := by
    ext μ
    simp [winding]
  have s := h y hy x hx (-l)
  rw [e, smul_neg, sub_neg_eq_add, ← norm_neg, neg_add, neg_sub, ← sub_eq_add_neg] at s
  exact s

theorem clearance {d δ : ℝ} {f g : Test} {b b' : Bool} {x y : Lattice N}
    (hd : 0 < d) (h : splitSupport d δ f g)
    (hx : wrapped d b f (position (d/N) x) ≠ 0)
    (hy : wrapped d b' g (position (d/N) y) ≠ 0) :
    δ ≤ 2 * (d / N) * distance x y := by
  obtain ⟨u, hu⟩ := lifted hx
  obtain ⟨v, hv⟩ := lifted hy
  obtain ⟨l, hl⟩ := match_lifts d x y u v
  have e := h _ hu _ hv l
  rw [hl] at e
  exact e.trans (norm_pos_le (by positivity) x y)

theorem far_slot {d δ : ℝ} {f g : Test} {b b' : Bool} {x y z : Lattice N}
    {t r : ℕ} (hd : 0 < d) (h : splitSupport d δ f g)
    (hx : wrapped d b f (position (d/N) x) ≠ 0)
    (hy : wrapped d b' g (position (d/N) y) ≠ 0)
    (hz : distance z x ≤ t) (hk : 2 * (d/N) * (t + (r:ℝ)) < δ) :
    r < distance z y := by
  by_contra! hn
  apply (not_lt_of_ge (clearance hd h hx hy)) (lt_of_le_of_lt _ hk)
  exact mul_le_mul_of_nonneg_left
    (by exact_mod_cast (dist_chain x z y).trans (Nat.add_le_add hz hn)) (by positivity)

end
end TargetThinGluino

#print axioms TargetThinGluino.splitSupport
#print axioms TargetThinGluino.splitSupport.symm
#print axioms TargetThinGluino.clearance
#print axioms TargetThinGluino.far_slot
