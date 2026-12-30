import Energy

/-! Continuity for rectangular products and the skew compression.
No differentiability of a spectral projection or square root is needed. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

open Filter Topology

theorem rect_mul {I J K : Type} [Fintype J] {f : ℝ → Matrix I J ℂ}
    {g : ℝ → Matrix J K ℂ} {F : Matrix I J ℂ} {G : Matrix J K ℂ}
    (h : Tendsto f (𝓝[≠] 0) (𝓝 F)) (k : Tendsto g (𝓝[≠] 0) (𝓝 G)) :
    Tendsto (fun t => f t * g t) (𝓝[≠] 0) (𝓝 (F*G)) := by
  have c : Continuous (fun z : Matrix I J ℂ × Matrix J K ℂ => z.1 * z.2) :=
    continuous_fst.matrix_mul continuous_snd
  exact (c.tendsto _).comp (h.prodMk_nhds k)

theorem rect_adj {I J : Type} {f : ℝ → Matrix I J ℂ} {F : Matrix I J ℂ}
    (h : Tendsto f (𝓝[≠] 0) (𝓝 F)) :
    Tendsto (fun t => (f t)ᴴ) (𝓝[≠] 0) (𝓝 Fᴴ) :=
  ((show Continuous (fun z : Matrix I J ℂ => zᴴ) from continuous_id.matrix_conjTranspose).tendsto _).comp h

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem skew_limit (A : ℝ → Op I) (Y V : Matrix I J ℂ)
    (F B u : ℝ → Matrix I J ℂ) (ha : ContinuousAt A 0)
    (hf : Tendsto F (𝓝[≠] 0) (𝓝 Y)) (hb : Tendsto B (𝓝[≠] 0) (𝓝 (-Y)))
    (hu : Tendsto u (𝓝[≠] 0) (𝓝 V)) :
    Tendsto (fun t => skewTest (A t) (F t - B t) (u t)) (𝓝[≠] 0)
      (𝓝 (skewTest (A 0) (Y - -Y) V)) := by
  have aa : Tendsto A (𝓝[≠] 0) (𝓝 (A 0)) := ha.continuousWithinAt
  exact (rect_mul (rect_adj hu) ((rect_mul (aa.sub aa.star) hu).add (hf.sub hb))).sub
    (rect_mul (rect_adj (hf.sub hb)) hu)

def diffCol (A : Op I) (X : Matrix I J ℂ) (t : ℝ) :=
  (t:ℂ)⁻¹ • ((A+1)*X)

#print axioms rect_mul
#print axioms rect_adj
#print axioms skew_limit
end Actual1655.EvenFlux
