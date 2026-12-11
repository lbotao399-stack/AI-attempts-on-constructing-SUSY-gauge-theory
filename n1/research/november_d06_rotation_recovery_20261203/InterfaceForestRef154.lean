import Mathlib.Algebra.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite identities for R154 independent referee. These do not formalize
the Wilson transfer, measure disintegration, shell estimates or D06. -/
namespace D06InterfaceForestRef154
-- The thermal second difference has this sign term by term, including unequal
-- exterior/interior eigenvalues, without comparing their spectral radii.
theorem thermalSquare (l v s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ s*t*l^2 - 2*s*t*l*v + s*t*v^2 := by
  calc
    0 ≤ (s*t)*(l-v)^2 := mul_nonneg (mul_nonneg hs ht) (sq_nonneg _)
    _ = _ := by ring

theorem fourStripEnergy (x y z w : ℝ) :
    (x+y+z+w)^2 ≤ 4*(x^2+y^2+z^2+w^2) := by
  nlinarith [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (x-w),
    sq_nonneg (y-z),sq_nonneg (y-w),sq_nonneg (z-w)]

section
variable {G : Type*} [Group G]
-- Relative consistency composes under concatenation; the same local corner
-- formula works after global tree completion with a data-dependent corner.
theorem treeConcat (a b c d h : G) :
    c⁻¹ * (a⁻¹ * h * b) * d = (a*c)⁻¹ * h * (b*d) := by group
-- Different root seeds appear once on the two ends of a registration test.
theorem interCellFactor (a b c d e f H J : G) :
    (a⁻¹*H*b) * e * (c⁻¹*J*d)⁻¹ * f⁻¹ =
      a⁻¹*H*(b*e*d⁻¹)*J⁻¹*(c*f⁻¹) := by group
end

-- Conditional defect/gain transfer uses no independence between Wilson faces.
theorem meanDebit (r h o c : ℝ) (hr : 0 ≤ r) (hh : h ≤ o)
    (hx : c ≤ r*h) : c ≤ r*o :=
  hx.trans (mul_le_mul_of_nonneg_left hh hr)

#print axioms thermalSquare
#print axioms fourStripEnergy
#print axioms treeConcat
#print axioms interCellFactor
#print axioms meanDebit
end D06InterfaceForestRef154
