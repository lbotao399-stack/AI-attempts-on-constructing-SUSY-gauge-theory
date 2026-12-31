import ChargeLimit.EquationRule

/-! Each signed link variation has its own exact normalized identity.
The odd factor is kept at the root and to the right. -/

noncomputable section
open Paper Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Equation
variable {N : ℕ+} {r : Bool} {x : Lattice N} {i : Fin 4} {a : Fin 3}

open LatticeWard (Readable pair expect_scale expect_sum expect_sub readable readable_sum)
variable {β : ℝ} {c : SU2 → ℝ} {O A B R S : Mark N}

def directed (r : Bool) (x : Lattice N) (α : Fin 4) (O : Mark N) : Mark N :=
  fun U => ∑ i, ∑ a, Clover.ori r •
    (markDiff r (coarse r x i) a O U * turnField x α i a)

def source (r : Bool) (β : ℝ) (hc : IsCutoff c) (x : Lattice N) (α : Fin 4) : Mark N :=
  fun U => ∑ i, ∑ a, Clover.ori r •
    (-force r (opposite N) (wilsonFamily N β hc) (coarse r x i) a U * turnField x α i a)

def average (A B : Mark N) : Mark N := fun U => (1/2:ℂ) • (A U + B U)

def linkVar (x : Lattice N) (α : Fin 4) (O : Mark N) :=
  average (directed false x α O) (directed true x α O)

def linkRow (β : ℝ) (hc : IsCutoff c) (x : Lattice N) (α : Fin 4) :=
  average (source false β hc x α) (source true β hc x α)

theorem attach (r : Bool) (β : ℝ) (hc : IsCutoff c) (h : Smooth O)
    (e : Edge N) (a : Fin 3) (y : Grassmann N) :
    Rule β c O (fun U => markDiff r e a O U * y)
      (fun U => -force r (opposite N) (wilsonFamily N β hc) e a U * y) := by
  have k := gauge_rule r β hc (h.map (LinearMap.mulRight ℂ y)) e a
  have l : markDiff r e a (fun U => O U * y) = fun U => markDiff r e a O U * y :=
    funext (diff_const_mul h r (spot r e) a y)
  have q : (fun U => O U * y * -force r (opposite N) (wilsonFamily N β hc) e a U) =
      fun U => O U * (-force r (opposite N) (wilsonFamily N β hc) e a U * y) := by
    funext U
    rw [mul_assoc,mul_neg,neg_mul,force_central]
  obtain ⟨h₁,h₂,h₃⟩ := k
  change Readable β c (markDiff r e a (fun U => O U * y)) at h₁
  simp only [LinearMap.mulRight_apply,pair,l,q] at *
  exact ⟨h₁,h₂,h₃⟩

theorem directed_rule (r : Bool) (β : ℝ) (hc : IsCutoff c) (h : Smooth O)
    (x : Lattice N) (α : Fin 4) :
    Rule β c O (directed r x α O) (source r β hc x α) :=
  Rule.sum fun i => Rule.sum fun a =>
    (attach r β hc h (coarse r x i) a (turnField x α i a)).scale (Clover.ori r)

theorem link_rule (β : ℝ) (hc : IsCutoff c) (h : Smooth O)
    (x : Lattice N) (α : Fin 4) :
    Rule β c O (linkVar x α O) (linkRow β hc x α) :=
  ((directed_rule false β hc h x α).add (directed_rule true β hc h x α)).scale (1/2)

end ChargeLimit.Equation
