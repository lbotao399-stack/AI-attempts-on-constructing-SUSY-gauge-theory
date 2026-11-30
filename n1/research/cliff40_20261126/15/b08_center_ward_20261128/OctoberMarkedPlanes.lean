-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Push
import Mathlib.Tactic

set_option autoImplicit false

namespace OctoberRecovery

/-- The scalar Cauchy inequality after comparing a marked fine cell to both
    three-step neighbors. The two terms represent central residual and
    the combined neighboring residual and kinetic energy, respectively. -/
theorem marked_plane_energy {y a b : ℝ}
    (h : 3*y^2 ≤ (a + (13/2)*b)^2) :
    (12/173)*y^2 ≤ a^2+b^2 := by
  nlinarith only [h, sq_nonneg (13*a-2*b)]

/-- Restore the bare mass throughout the stated cap using the original
    fine-cell variance, then apply the preceding supported-spinor estimate. -/
theorem marked_plane_massive {kin res normfine normcoarse m : ℝ}
    (hr : 0 ≤ res) (hcap : -(1/2592 : ℝ) ≤ m)
    (hf : 0 ≤ normfine) (hg : normfine ≤ (49/2)*kin+2*res+6*normcoarse)
    (he : (12/173)*normcoarse ≤ kin+res) :
    (827/12456)*normcoarse ≤ kin+res+m*normfine := by
  have hm := mul_le_mul_of_nonneg_right hcap hf
  linarith

/-- The conditional negative-sign probability which still permits the
    lower bound one sixteenth for the normalized signed operator. -/
theorem marked_plane_signed {p : ℝ} (hp : p < (97/98188 : ℝ)) :
    1/16 < ((1-p)*(827/12456)-4*p)/(1-2*p) := by
  rw [lt_div_iff₀ (by linarith : 0 < 1-2*p)]
  linarith

#print axioms marked_plane_energy
#print axioms marked_plane_massive
#print axioms marked_plane_signed
end OctoberRecovery
