import Recon.Proof.TorusMajorana
import Recon.Proof.TorusMeasure

/-!
# The expectation of P is invariant (node 6)

The Berezin integral changes by one number, the Jacobian of `csub d`. It cancels against the vacuum integral, or the vacuum integral is zero and both
sides are zero.
-/

noncomputable section
namespace Recon.Torus
open LatticeDag LatticeDag.Split LatticeGap LatticeGap.Xi LatticeMove MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01

variable {n : ℕ} [NeZero n]

/-- The Jacobian. -/
def cjac (n : ℕ) [NeZero n] (d : Fin 4 → ℤ) : ℂ := jac (cslot (n := n) d) (csgn d)

theorem berezin_csub (d : Fin 4 → ℤ) (U : Config n) (m : ℝ) (x : Obs n) :
    Magnetic.berezin U m (csub d x) = cjac n d * Magnetic.berezin (cmove d U) m x := by
  rw [Exchange.magnetic_eq, Exchange.magnetic_eq]
  exact berezinOf_subst _ _ (majoranaMove n d U m) x

theorem integral_csub (d : Fin 4 → ℤ) (β m : ℝ) (O : Config n → Obs n) :
    Magnetic.integral β m (fun U => csub d (O (cmove d U))) = cjac n d * Magnetic.integral β m O := by
  unfold Magnetic.integral
  rw [← haarMove n d fun U => (Magnetic.gaugeDensity β U : ℂ) * Magnetic.berezin U m (O U), ← integral_const_mul]
  congr 1
  funext U
  rw [berezin_csub, densityMove]; ring

/-- **Node 6.** -/
theorem expectMove : ExpectMove := fun n _ d β m O => by
  have hd : Magnetic.vacuum n β m = cjac n d * Magnetic.vacuum n β m := by
    have := integral_csub (n := n) d β m fun _ => 1
    simpa only [map_one] using this
  unfold Magnetic.expect
  rw [integral_csub]
  by_cases h0 : Magnetic.vacuum n β m = 0
  · simp [h0]
  · have : cjac n d = 1 := mul_right_cancel₀ h0 (by rw [one_mul, ← hd])
    rw [this, one_mul]

example : ExpectMove := expectMove

end Recon.Torus
#print axioms Recon.Torus.expectMove
