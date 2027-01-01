import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Exponential

/-! Original primary p150 grade assignment on the actual short
analytic exponent BEFORE a single Mayer. The caller supplies
the true local straight directional analytic germ F(λ b,λ a)
on the original axial chart (same field and actual row).
No new physical coefficient, independent grade Mayer, or
discarded degree-two cut mismatch. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

/-- Directional Taylor value at the ACTUAL local argument:
λ is the real radial parameter, so the homogeneous degree n
is ordinary nth derivative at zero divided by n!. -/
def actualOldShortTaylor432(f:ℝ→ℂ)(n:ℕ):ℂ:=
  iteratedDeriv n f 0/(n.factorial:ℂ)

/-- Actual remainder is the difference from finite Taylor
polynomial on this same germ. Its analytic O(radius^(k+1))
bound needs original (11.8), not this exact algebra. -/
def actualOldShortRemainder432(f:ℝ→ℂ)(k:ℕ):ℂ:=
  f 1-∑n∈Finset.range (k+1),actualOldShortTaylor432 f n

/-- Original classical exponent F carries beta. Degree 3→grade1,
degree4→grade2, degree≥5 AND actual degree2 cut mismatch→grade3.
Same one common outer profile on each component. -/
def actualOldClassicalShortGrade432(f:ℝ→ℂ)(β:ℂ)(outer:ℝ):Fin 3→ℂ
  | ⟨0,_⟩=>-β*(outer:ℂ)*actualOldShortTaylor432 f 3
  | ⟨1,_⟩=>-β*(outer:ℂ)*actualOldShortTaylor432 f 4
  | _=>-β*(outer:ℂ)*(actualOldShortTaylor432 f 2+actualOldShortRemainder432 f 4)

/-- Unscaled determinant/Haar/loop: degree2→grade2,
degree≥3→grade3; there is no grade1. -/
def actualOldUnscaledShortGrade432(f:ℝ→ℂ)(outer:ℝ):Fin 3→ℂ
  | ⟨0,_⟩=>0
  | ⟨1,_⟩=>-(outer:ℂ)*actualOldShortTaylor432 f 2
  | _=>-(outer:ℂ)*actualOldShortRemainder432 f 2

/-- Constant and linear zeros are the exact genuine original
flat-germ supplier. The degree2 coefficient is NOT dropped.
If the outer profile is zero, call this totalized expression
only via its zero-safe protected actual source. -/
theorem actualOldClassicalShortGrade_sum432(f:ℝ→ℂ)(β:ℂ)(outer:ℝ)
    (h0:actualOldShortTaylor432 f 0=0)(h1:actualOldShortTaylor432 f 1=0):
    (∑i:Fin 3,actualOldClassicalShortGrade432 f β outer i)=
      -β*(outer:ℂ)*f 1:=by
  simp [Fin.sum_univ_three,actualOldClassicalShortGrade432,actualOldShortRemainder432,
    Finset.sum_range_succ,h0,h1]
  ring

theorem actualOldUnscaledShortGrade_sum432(f:ℝ→ℂ)(outer:ℝ)
    (h0:actualOldShortTaylor432 f 0=0)(h1:actualOldShortTaylor432 f 1=0):
    (∑i:Fin 3,actualOldUnscaledShortGrade432 f outer i)=
      -(outer:ℂ)*f 1:=by
  simp [Fin.sum_univ_three,actualOldUnscaledShortGrade432,actualOldShortRemainder432,
    Finset.sum_range_succ,h0,h1]
  ring

/-- One Mayer with the ORIGINAL internal graded exponent.
Never independently multiply exp(ζ^k G_k)-1 per grade. -/
def actualOldGradedShortMayer432(q:Fin 3→ℂ)(ζ:ℂ):ℂ:=
  Complex.exp (∑i:Fin 3,ζ^(i.val+1)*q i)-1

theorem actualOldClassicalShortMayerOne432(f:ℝ→ℂ)(β:ℂ)(outer:ℝ)
    (h0:actualOldShortTaylor432 f 0=0)(h1:actualOldShortTaylor432 f 1=0):
    actualOldGradedShortMayer432 (actualOldClassicalShortGrade432 f β outer) 1=
      Complex.exp (-β*(outer:ℂ)*f 1)-1:=by
  simp only [actualOldGradedShortMayer432,one_pow,one_mul]
  rw [actualOldClassicalShortGrade_sum432 f β outer h0 h1]

theorem actualOldUnscaledShortMayerOne432(f:ℝ→ℂ)(outer:ℝ)
    (h0:actualOldShortTaylor432 f 0=0)(h1:actualOldShortTaylor432 f 1=0):
    actualOldGradedShortMayer432 (actualOldUnscaledShortGrade432 f outer) 1=
      Complex.exp (-(outer:ℂ)*f 1)-1:=by
  simp only [actualOldGradedShortMayer432,one_pow,one_mul]
  rw [actualOldUnscaledShortGrade_sum432 f outer h0 h1]

end Step17Source.Occupied.Marked
