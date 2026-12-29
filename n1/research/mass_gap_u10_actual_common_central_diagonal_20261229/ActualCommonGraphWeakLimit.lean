import XuGap.ActualCommonGraphAlgebra
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H ι I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  {l:Filter I} [l.NeBot] (X:I→H→L[ℂ]H) (Y:H→L[ℂ]H)
  (hW:∀ u v:H,Tendsto (fun n=>⟪u,X n v⟫_ℂ) l (𝓝 ⟪u,Y v⟫_ℂ))

include hW in
omit [l.NeBot] in
theorem actualCommonGraph_adjointWeak (u v:H):
    Tendsto (fun n=>⟪u,ContinuousLinearMap.adjoint (X n) v⟫_ℂ) l
      (𝓝 ⟪u,ContinuousLinearMap.adjoint Y v⟫_ℂ):=by
  have h:= (continuous_star.tendsto ⟪v,Y u⟫_ℂ).comp (hW v u)
  have he (A:H→L[ℂ]H):⟪u,ContinuousLinearMap.adjoint A v⟫_ℂ=star ⟪v,A u⟫_ℂ:=by
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (inner_conj_symm (𝕜:=ℂ) (A u) v).symm
  simp_rw [he]
  exact h

include hW in
theorem actualCommonFieldGraph_weakLimit (A:FieldGraph H)
    (hX:∀ n,A.Stable (X n) (X n)):A.Stable Y Y:=by
  intro u v huv
  change graphPair (Y u) (Y v)∈A.space
  have he := (Submodule.orthogonal_orthogonal_eq_closure A.space).trans
    A.closed.submodule_topologicalClosure_eq
  rw [←he,Submodule.mem_orthogonal]
  intro w hw
  have h0 (n:I):⟪w,graphPair (X n u) (X n v)⟫_ℂ=0:=
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hw _ (hX n _ _ huv))
  have hlim:Tendsto (fun n=>⟪w,graphPair (X n u) (X n v)⟫_ℂ) l
      (𝓝 ⟪w,graphPair (Y u) (Y v)⟫_ℂ):=by
    simp only [WithLp.prod_inner_apply,graphPair,WithLp.equiv_symm_fst,WithLp.equiv_symm_snd]
    exact (hW _ u).add (hW _ v)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr (fun n=>(h0 n).symm))

include hW in
theorem actualCommonGraph_weakLimit
    (hX:∀ n,GraphComm S.resolution.dense (F.fields univ) (X n)):
    GraphComm S.resolution.dense (F.fields univ) Y:=by
  intro A hA
  constructor
  · exact actualCommonFieldGraph_weakLimit X Y hW _ (fun n=>(hX n A hA).1)
  · exact actualCommonFieldGraph_weakLimit (fun n=>ContinuousLinearMap.adjoint (X n))
      (ContinuousLinearMap.adjoint Y) (actualCommonGraph_adjointWeak X Y hW) _
      (fun n=>(hX n A hA).2)

#print axioms XuGap.actualCommonGraph_adjointWeak
#print axioms XuGap.actualCommonFieldGraph_weakLimit
#print axioms XuGap.actualCommonGraph_weakLimit
end XuGap
