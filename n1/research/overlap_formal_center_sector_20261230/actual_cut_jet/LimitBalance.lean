import Balance

/-! Continuity of the balanced expression, evaluated at the orthogonal response. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

open Filter Topology
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

theorem balance_limit (A : ℝ → Op I) (X Y V : Matrix I J ℂ) (v : ℝ → Matrix I J ℂ)
    (K : Op J) (ha : ContinuousAt A 0)
    (hf : Tendsto (fun t => diffCol (A t) X t) (𝓝[≠] 0) (𝓝 Y))
    (hb : Tendsto (fun t => diffCol (star (A t)) X t) (𝓝[≠] 0) (𝓝 (-Y)))
    (hu : Tendsto (fun t => remainderCol X (v t) t) (𝓝[≠] 0) (𝓝 V))
    (orth : Xᴴ * V = 0) (sk : skewTest (A 0) (Y - -Y) V = (4:ℂ) • K) :
    Tendsto (fun t => limitExpr
      (skewTest (A t) (diffCol (A t) X t - diffCol (star (A t)) X t) (remainderCol X (v t) t))
      (-(Xᴴ * remainderCol X (v t) t)) ((diffCol (star (A t)) X t)ᴴ * v t))
      (𝓝[≠] 0) (𝓝 K) := by
  have ht : Tendsto (fun t:ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using
      (show Tendsto (fun t:ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝 ((0:ℝ):ℂ)) from
        Complex.continuous_ofReal.continuousWithinAt)
  have hv : Tendsto v (𝓝[≠] 0) (𝓝 X) := by
    have h := (tendsto_const_nhds (x:=X)).add (ht.smul hu)
    rw [zero_smul,add_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t tn
    exact restore_col X (v t) t tn
  have hs := skew_limit A Y V _ _ _ ha hf hb hu
  rw [sk] at hs
  have hT := (rect_mul (tendsto_const_nhds (x:=Xᴴ)) hu).neg
  rw [orth,neg_zero] at hT
  have hc := rect_mul (rect_adj hb) hv
  have h := (tendsto_const_nhds (x:=(1/4:ℂ))).smul
    ((hs.sub ((tendsto_const_nhds (x:=(2:ℂ))).smul
      ((rect_mul (rect_adj hT) hc).sub (rect_mul (rect_adj hc) hT)))).add
        ((tendsto_const_nhds (x:=(8:ℂ))).smul (rect_mul (rect_adj hT) hT)))
  rw [Matrix.conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,sub_zero,smul_zero,sub_zero,
    Matrix.zero_mul,smul_zero,add_zero,smul_smul,show (1/4:ℂ)*4=1 by norm_num,one_smul] at h
  exact h

#print axioms balance_limit
end Actual1655.EvenFlux
