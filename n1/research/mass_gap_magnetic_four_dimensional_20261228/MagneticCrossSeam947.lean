import XuGap.MagneticDiracAnticommutator947
namespace XuGap.MagneticCrossSeam947
noncomputable section
open XuGap.MagneticSpin947 XuGap.MagneticGammaHermitian947
open XuGap.MagneticMixedDerivatives947 XuGap.MagneticDiracAnticommutator947

/-- Actual affine coordinate line derivative of a differentiable cover
section. The directional derivative is the same pD used in D. -/
theorem line_deriv (f:MagCoord→Spin) (x:MagCoord) (j:Fin 4)
    (hf:DifferentiableAt ℝ f x) :
    HasDerivAt (fun t:ℝ=>f (x+t • e j)) (pD j f x) 0 := by
  have hline : HasDerivAt (fun t:ℝ=>x+t • e j) (e j) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (e j)).const_add x
  have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hline (by simp only [zero_smul,add_zero])
  simpa only [pD] using h

/-- Crossing a seam in a different magnetic coordinate commutes with the
differentiation along this coordinate, when the original transition is
constant along that line. No smoothness of the transition is used. -/
theorem partial_cross_seam (f:MagCoord→Spin) (ω:MagCoord→ℂ) (j k:Fin 4)
    (hf:Differentiable ℝ f)
    (hs:∀ x, f (x+e k)=ω x • f x)
    (hline:∀ (x:MagCoord) (t:ℝ), ω (x+t • e j)=ω x)
    (x:MagCoord) :
    pD j f (x+e k)=ω x • pD j f x := by
  have h1 := line_deriv f (x+e k) j (hf _)
  have h2 := (line_deriv f x j (hf _)).const_smul (ω x)
  have he : (fun t:ℝ=>f (x+e k+t • e j)) =
      fun t:ℝ=>ω x • f (x+t • e j) := by
    funext t
    rw [show x+e k+t • e j=x+t • e j+e k by abel,hs,hline]
  rw [he] at h1
  exact h1.unique h2

/-- Both raw directional and actual affine connection pieces preserve
the same magnetic transition in every cross-plane derivative. -/
theorem cov_cross_seam (m n:ℕ) (f:MagCoord→Spin) (ω:MagCoord→ℂ) (j k:Fin 4)
    (hf:Differentiable ℝ f) (hs:∀ x, f (x+e k)=ω x • f x)
    (hline:∀ (x:MagCoord) (t:ℝ), ω (x+t • e j)=ω x)
    (hc:∀ x, magneticC m n j (x+e k)=magneticC m n j x)
    (x:MagCoord) :
    cov (magneticC m n) j f (x+e k)=ω x • cov (magneticC m n) j f x := by
  unfold cov
  rw [partial_cross_seam f ω j k hf hs hline,hc,hs,smul_add,smul_comm (magneticC m n j x) (ω x)]

/-- The complete other-plane Dirac image has the same physical unitary
seam, not just its unconnected ordinary derivative. -/
theorem D_cross_seam (m n:ℕ) (f:MagCoord→Spin) (ω:MagCoord→ℂ) (i j k:Fin 4)
    (hf:Differentiable ℝ f) (hs:∀ x, f (x+e k)=ω x • f x)
    (hlinei:∀ (x:MagCoord) (t:ℝ), ω (x+t • e i)=ω x)
    (hlinej:∀ (x:MagCoord) (t:ℝ), ω (x+t • e j)=ω x)
    (hci:∀ x, magneticC m n i (x+e k)=magneticC m n i x)
    (hcj:∀ x, magneticC m n j (x+e k)=magneticC m n j x)
    (x:MagCoord) :
    D m n i j f (x+e k)=ω x • D m n i j f x := by
  unfold D
  rw [cov_cross_seam m n f ω i k hf hs hlinei hci,
      cov_cross_seam m n f ω j k hf hs hlinej hcj,gamma_smul,gamma_smul,smul_add]

end
end XuGap.MagneticCrossSeam947
#print axioms XuGap.MagneticCrossSeam947.line_deriv
#print axioms XuGap.MagneticCrossSeam947.partial_cross_seam
#print axioms XuGap.MagneticCrossSeam947.cov_cross_seam
#print axioms XuGap.MagneticCrossSeam947.D_cross_seam
