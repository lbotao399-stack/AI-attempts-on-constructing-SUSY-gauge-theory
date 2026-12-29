import XuGap.ActualCommonRNPointFormAssembly
noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H D:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [AddCommGroup D] [Module ℂ D]
  {E:EnergyPieces D H} (P:PointForm E)

/-- Uniform rectangle bound prior to taking the physical point-form limit. -/
theorem actualRNPointRectangle_bound (x:Momentum) (u v:D) (n:ℕ):
  ‖∑ j∈range n,∑ k∈range n,⟪E.piece j u,P.block x j k (E.piece k v)⟫_ℂ‖≤
    4*P.C*E.p (P.m+2) u*E.p (P.m+2) v:=by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => P.block_bound x u v j k)).trans ?_)
  simp_rw [← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum]
  have h1:=E.weight_sum P.m n u
  have h2:=E.weight_sum P.m n v
  have h: P.C*(∑ j∈range n,(1+(j:ℝ))^P.m*‖E.piece j u‖)*
      (∑ k∈range n,(1+(k:ℝ))^P.m*‖E.piece k v‖)≤
      P.C*(2*E.p (P.m+2) u)*(2*E.p (P.m+2) v):=
    mul_le_mul (mul_le_mul_of_nonneg_left h1 P.nonneg) h2 (by positivity) (mul_nonneg P.nonneg (mul_nonneg (by norm_num) (apply_nonneg _ _)))
  exact h.trans_eq (by ring)

variable (Q:PointForm E)
include Q in
/-- Adjoints transfer from actual literal band pair read before taking
point limit; no independent sharp-time operator adjoint. -/
theorem actualRNPointForm_adjoint (x:Momentum) (u v:D)
    (h:∀ j k,⟪E.piece j u,Q.block x j k (E.piece k v)⟫_ℂ=
      conj ⟪E.piece k v,P.block x k j (E.piece j u)⟫_ℂ):
    Q.read x u v=conj (P.read x v u):=by
  have hEq:∀ n:ℕ, (∑ j∈range n,∑ k∈range n,⟪E.piece j u,Q.block x j k (E.piece k v)⟫_ℂ)=
      conj (∑ j∈range n,∑ k∈range n,⟪E.piece j v,P.block x j k (E.piece k u)⟫_ℂ):=by
    intro n
    simp only [h,map_sum]
    exact Finset.sum_comm
  exact tendsto_nhds_unique (Q.resolve x u v)
    (((Complex.continuous_conj.tendsto (P.read x v u)).comp (P.resolve x v u)).congr' (Eventually.of_forall fun n=>(hEq n).symm))

#print axioms XuGap.actualRNPointRectangle_bound
#print axioms XuGap.actualRNPointForm_adjoint
end XuGap
