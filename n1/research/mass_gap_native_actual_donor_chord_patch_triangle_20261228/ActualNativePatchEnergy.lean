import XuGap.ActualNativeAdjointEnergy
namespace XuGap.ActualNativePatchEnergy
noncomputable section
open scoped BigOperators Matrix
variable {I:Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- The same finite raw norm through the genuine intermediate Band,
without any root count or normalization. -/
theorem matrix_energy_triangle
    (A B C:Matrix I I ℂ) (d e:ℝ) (hd:0≤d) (he:0≤e)
    (v:I→ℂ)
    (hAB:∑ i,‖(A-B).mulVec v i‖^2≤d^2*∑ i,‖v i‖^2)
    (hBC:∑ i,‖(B-C).mulVec v i‖^2≤e^2*∑ i,‖v i‖^2):
    ∑ i,‖(A-C).mulVec v i‖^2≤(d+e)^2*∑ i,‖v i‖^2:=by
  let E:=EuclideanSpace ℂ I
  let x:E:=(WithLp.equiv 2 (I→ℂ)).symm v
  let u:E:=(WithLp.equiv 2 (I→ℂ)).symm ((A-B).mulVec v)
  let w:E:=(WithLp.equiv 2 (I→ℂ)).symm ((B-C).mulVec v)
  have hu:‖u‖^2≤d^2*‖x‖^2:=by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    exact hAB
  have hw:‖w‖^2≤e^2*‖x‖^2:=by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    exact hBC
  have hu':‖u‖≤d*‖x‖:=by
    have hn:0≤d*‖x‖:=by positivity
    nlinarith [norm_nonneg u]
  have hw':‖w‖≤e*‖x‖:=by
    have hn:0≤e*‖x‖:=by positivity
    nlinarith [norm_nonneg w]
  have h:‖u+w‖≤(d+e)*‖x‖:=(norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add hu' hw')
  have hv:u+w=(WithLp.equiv 2 (I→ℂ)).symm ((A-C).mulVec v):=by
    have hs:A-B+(B-C)=A-C:=by abel
    ext i
    change ((A-B).mulVec v i)+((B-C).mulVec v i)=(A-C).mulVec v i
    exact congrArg (fun f:I→ℂ=>f i) ((Matrix.add_mulVec (A-B) (B-C) v).symm.trans (congrArg (fun M:Matrix I I ℂ=>M.mulVec v) hs))
  rw [hv] at h
  have hh:=pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2] at hh
  exact hh

end
end XuGap.ActualNativePatchEnergy
#print axioms XuGap.ActualNativePatchEnergy.matrix_energy_triangle