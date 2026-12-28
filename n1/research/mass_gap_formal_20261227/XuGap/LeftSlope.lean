import XuGap.PointLorentz

/-!
# The undotted part of a real Lorentz derivative

The second coefficient records the dotted variation. Keeping it during
the computation permits product rules for matrix entries that are only
real differentiable.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {f g : ℂ → ℂ} {a b : ℂ}

def LeftSlope (f : ℂ → ℂ) (a : ℂ) :=
  ∃ b : ℂ, ∀ c : ℂ, HasDerivAt (fun t : ℝ => f (c*t)) (a*c + b*conj c) 0

theorem LeftSlope.unique (h : LeftSlope f a) (k : LeftSlope f b) : a = b := by
  obtain ⟨u,h⟩ := h
  obtain ⟨v,k⟩ := k
  have e := (h 1).unique (k 1)
  have w := (h Complex.I).unique (k Complex.I)
  simp only [map_one,mul_one] at e
  simp only [Complex.conj_I,mul_neg,← sub_eq_add_neg,← sub_mul] at w
  have c := mul_right_cancel₀ Complex.I_ne_zero w
  linear_combination e / 2 + c / 2

theorem LeftSlope.const (d : ℂ) : LeftSlope (fun _ => d) 0 :=
  ⟨0,fun c => by simpa using hasDerivAt_const (x := (0:ℝ)) d⟩

theorem LeftSlope.add (h : LeftSlope f a) (k : LeftSlope g b) :
    LeftSlope (fun z => f z + g z) (a+b) := by
  obtain ⟨u,h⟩ := h
  obtain ⟨v,k⟩ := k
  refine ⟨u+v,fun c => ?_⟩
  convert (h c).add (k c) using 1
  ring

theorem LeftSlope.mul (h : LeftSlope f a) (k : LeftSlope g b) :
    LeftSlope (fun z => f z * g z) (a*g 0 + f 0*b) := by
  obtain ⟨u,h⟩ := h
  obtain ⟨v,k⟩ := k
  refine ⟨u*g 0 + f 0*v,fun c => ?_⟩
  convert (h c).mul (k c) using 1
  simp only [Complex.ofReal_zero,mul_zero]
  ring

theorem LeftSlope.scalar (h : LeftSlope f a) (z : ℂ) :
    LeftSlope (fun w => z * f w) (z*a) := by
  simpa using (LeftSlope.const z).mul h

#print axioms XuGap.LeftSlope.unique
#print axioms XuGap.LeftSlope.const
#print axioms XuGap.LeftSlope.add
#print axioms XuGap.LeftSlope.mul
#print axioms XuGap.LeftSlope.scalar

end XuGap
