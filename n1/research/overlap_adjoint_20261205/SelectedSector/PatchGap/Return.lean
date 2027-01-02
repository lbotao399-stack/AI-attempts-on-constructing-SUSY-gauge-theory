import PatchGap.Axes

/-! The error estimate in the tested frame uses the copied configuration only on the four physical links. No smallness is assumed in the global gauge. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualU1GaugeAdmissionU01 Matrix

variable [NeZero n] (g : Site n → SU2) (V : Config n) (z : Coordinate n)

open ActualNativeLocalGapRow851 ActualNativeAdditiveAxialCurl851

variable (x : Coordinate n) {t : ℝ}

def curlCost := 3 * ∑ i, directCost i

theorem local_estimate {p : CurlRead n}
    (h : Weak (gauge g V) (loop p) t) (hs : flipCost*t ≤ 1) :
    |(∑ j, rot ((g x.1.1)⁻¹*g p.1) x.2 j * dCurv V p j z) -
      component (fun e => rot (g e.1)) x (PhysicalWindows.face p) z| ≤ curlCost*t := by
  rw [direct_mix,back g z x (face_entries p)]
  exact contract g z x _ _ directCost fun i j => dCurv_error h hs i (z.1,j)

theorem local_support {p : CurlRead n} (h : z.1 ∉ possible (loop p)) :
    component (fun e => rot (g e.1)) x (PhysicalWindows.face p) z = 0 := by
  rw [back g z x (face_entries p)]
  have k (i j : Fin 3) : PhysicalWindows.face p (spike i (z.1,j)) = 0 := by
    rw [← flat_curl]
    exact dCurv_zero _ _ _ _ h
  simp only [k,mul_zero,Finset.sum_const_zero]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.curlCost
#print axioms XuGap.PatchGap.local_estimate
#print axioms XuGap.PatchGap.local_support
