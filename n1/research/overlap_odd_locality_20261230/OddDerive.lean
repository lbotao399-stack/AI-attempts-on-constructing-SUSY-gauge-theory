import OddExtend
import OddAll

/-!
# Odd locality for the original spacelike Schwartz tests
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

theorem locality : Claim := by
  intro T s d ht hu c V W pV pW f g h
  apply add_eq_zero_iff_eq_neg.mp
  change pair T V W f g = 0
  apply extend_right d
  intro g' cg bg
  rw [exchange]
  apply extend_right d
  intro f' cf bf
  rw [exchange]
  exact compact_all s d ht hu c V W pV pW f' g' cf cg
    (fun x hx y hy => h x (bf hx) y (bg hy))

#print axioms OddLocal.locality
end OddLocal
