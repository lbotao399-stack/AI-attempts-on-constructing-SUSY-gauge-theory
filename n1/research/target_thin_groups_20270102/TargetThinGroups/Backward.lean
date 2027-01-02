import TargetThinGroups.Late

/-! One reverse step. Both the guard for the recurrence and the bound on its output hold for the given data. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
variable {J D B t P ρ p g h v : ℝ}
theorem backward (hx : late L D c J B x) (hl : 1 ≤ L) (hc : 0 < c)
    (hj : 0 ≤ J) (hB : 0 ≤ B) (hC : 1 ≤ C)
    (hy : x ≤ y) (ht : 0 < t) (hP : 8 ≤ P)
    (hr : 0 ≤ ρ) (u : 0 ≤ r) (sm : r + ρ ≤ 1/4)
    (budget : ρ * P ^ (2*C+1) ≤ 1) (small : B*C*r ≤ 1/8) (sq : 2*(C*r)^2 ≤ r)
    (hp : 0 ≤ p) (ps : p ≤ B * x ^ ((1:ℝ)/40)) (pu : p ≤ P * rise x t)
    (hg : 0 ≤ g) (ge : g ≤ ordinary C r y + thin C ρ P y t)
    (a : 0 ≤ h) (prev : h ≤ (r+ρ) * screen c y)
    (rec : step L D c J x p g h v) :
    p*(g+h) ≤ 1/2 ∧ v ≤ (r+ρ) * screen c x := by
  obtain ⟨e,f⟩ := one_group hx.1 hy ht hB hP hC hr u budget small sq hp ps pu hg ge
  have d := add_nonneg u hr
  have j := guard hp (hx.2.2.1 p ps y hy) sm e prev d
  have l := prev.trans (mul_le_of_le_one_right d (screen_le hc (hx.1.trans hy)))
  exact ⟨j,(rec j).trans (multiple_le hl hj hp (by linarith) d a l f (hx.2.1 p hp ps))⟩

end
end TargetThinGroups

#print axioms TargetThinGroups.backward
