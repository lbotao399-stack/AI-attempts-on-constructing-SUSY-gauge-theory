import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
namespace XuGap.NativeSchwartz
noncomputable section
/-- In scaled Euclidean time the one actual profile is supported strictly
inside its original slab (δ, ε−δ). Reflection through time zero puts the
reflected atom at −s. The physical scaled gap is at least 2aδ. -/
theorem originalU10ShortTwoGap851 {a δ s t:ℝ} (ha:0<a)(hs:δ≤s)(ht:δ≤t):
    2*a*δ≤a*t-(-a*s):=by
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hs),mul_nonneg ha.le (sub_nonneg.mpr ht)]

/-- Original slab A at s, adjoint reflected within ε at ε−s, prepend
shifts the old atom by ε. An additional fixed scaled heat shift T is
applied to the two-atom word before reflection through zero. Exact
positions of the four reflected atoms are used, not a collision limit. -/
def originalU10ShortFourTimes851 (ε T s₁ s₂ s₃ s₄:ℝ): Fin 4→ℝ
  | 0 => -T-ε-s₁
  | 1 => -T-ε+s₂
  | 2 => T+ε-s₃
  | 3 => T+ε+s₄

theorem originalU10ShortFourGaps851 {a δ ε T s₁ s₂ s₃ s₄:ℝ}
    (ha:0<a)(hδ:0<δ)(hT:0≤T)
    (h₁:δ≤s₁)(h₂:δ≤s₂)(h₃:δ≤s₃)(h₄:δ≤s₄)
    (h₂':s₂≤ε-δ)(h₃':s₃≤ε-δ)
    (i j:Fin 4)(hij:i<j):
    2*a*δ≤a*(originalU10ShortFourTimes851 ε T s₁ s₂ s₃ s₄ j)-
      a*(originalU10ShortFourTimes851 ε T s₁ s₂ s₃ s₄ i):=by
  have h01:2*δ≤(-T-ε+s₂)-(-T-ε-s₁):=by linarith
  have h12:2*δ≤(T+ε-s₃)-(-T-ε+s₂):=by linarith
  have h23:2*δ≤(T+ε+s₄)-(T+ε-s₃):=by linarith
  have h02:2*δ≤(T+ε-s₃)-(-T-ε-s₁):=by linarith
  have h03:2*δ≤(T+ε+s₄)-(-T-ε-s₁):=by linarith
  have h13:2*δ≤(T+ε+s₄)-(-T-ε+s₂):=by linarith
  fin_cases i <;> fin_cases j <;> simp_all [originalU10ShortFourTimes851] <;>
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr h01)]
#print axioms originalU10ShortTwoGap851
#print axioms originalU10ShortFourGaps851
end
end XuGap.NativeSchwartz
