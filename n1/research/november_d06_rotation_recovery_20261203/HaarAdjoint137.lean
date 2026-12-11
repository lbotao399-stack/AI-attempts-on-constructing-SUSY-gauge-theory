import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

namespace D06Haar137

/-- Coefficient of the first jet of the two radial ODEs' Wronskian,
including the derivative of s³. All analytic integration is separate. -/
theorem radial_wronskian (s u v du dv ddu ddv r : ℝ)
    (hu0 : s^2*ddu + 3*s*du = s^2*u)
    (hvr : s^2*ddv + 3*s*dv = (s^2+4*r)*v) :
    3*s^2*(u*dv-v*du) + s^3*(du*dv+u*ddv-dv*du-v*ddu)
      = 4*r*s*u*v := by
  nlinarith only [congrArg (fun z : ℝ => z*(s*u)) hvr,
                  congrArg (fun z : ℝ => z*(s*v)) hu0]

/-- Passing from the original (scaled) Wronskian to the raw log-derivative
difference introduces no extra beta or spin normalization. -/
theorem divided_difference {s u v du dv r a : ℝ}
    (hs : s ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hwr : s^3*(u*dv-v*du)=4*r*a) :
    dv/v-du/u = r*(4*a/(s^3*u*v)) := by
  field_simp [hs, hu, hv]
  nlinarith only [hwr]

/-- On the common smooth core the central real square root S commutes with
each endpoint derivative; these are the actual three Gram components. -/
theorem endpoint_gram {A : Type*} [Ring A] (S D₁ D₂ D₃ : A)
    (h₁ : S*D₁=D₁*S) (h₂ : S*D₂=D₂*S) (h₃ : S*D₃=D₃*S) :
    (-S*D₁)*(D₁*S)+(-S*D₂)*(D₂*S)+(-S*D₃)*(D₃*S) =
      S^2*(-(D₁^2+D₂^2+D₃^2)) := by
  have one (D : A) (h : S*D=D*S) :
      (-S*D)*(D*S)= -(S*S*(D*D)) := by
    calc
      _ = -(S*(D*(D*S))) := by noncomm_ring
      _ = -(S*(D*(S*D))) := by rw [h]
      _ = -(S*((D*S)*D)) := by noncomm_ring
      _ = -(S*((S*D)*D)) := by rw [h]
      _ = _ := by noncomm_ring
  rw [one D₁ h₁, one D₂ h₂, one D₃ h₃]
  noncomm_ring

theorem true_endpoints (x y b b₀ l r : ℝ) (hl : b-b₀=l) (hr : b-b₀=r) :
    ((x+y)/2)*b = ((x+y)/2)*b₀ + (x*l+y*r)/2 := by
  rw [← hl, ← hr]; ring

/-- Pointwise precisely the squared-Casimir domination needed in the
external and charged source moment, not a global derivative norm. -/
theorem quarter_moment (z c r : ℝ) (hz : 0 ≤ z) (hb : z ≤ c*r) :
    z^2 ≤ c^2*r^2 := by
  have hplus : 0 ≤ c*r+z := by linarith
  nlinarith only [mul_nonneg (sub_nonneg.mpr hb) hplus]

theorem adjusted_band (a b h : ℝ) :
    Real.exp (-a) * Real.exp (b*(h-(h-a/(2*b)))) = Real.exp (-a/2) ∨ b=0 := by
  by_cases hb : b=0
  · exact Or.inr hb
  · left
    rw [← Real.exp_add]
    congr 1
    field_simp [hb]
    ring

#print axioms radial_wronskian
#print axioms divided_difference
#print axioms endpoint_gram
#print axioms true_endpoints
#print axioms quarter_moment
#print axioms adjusted_band

end D06Haar137
