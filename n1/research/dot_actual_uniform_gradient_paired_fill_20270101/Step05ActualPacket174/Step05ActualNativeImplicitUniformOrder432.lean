import Step05ActualNativeImplicitHigherPrice432

/-! Finite-order uniform implicit graph derivatives: constants chosen
before E,Z and hence before any actual frame roster. The exact genuine
vertical lower bound and all joint Y derivative caps determine the
recursion. No dimensional compactness or uniform IFT radius assumed;
a local actual ψ germ and its equation are used at the chosen point. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Filter
open scoped Topology ContDiff BigOperators
set_option maxHeartbeats 1800000
variable {E Z:Type}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup Z][NormedSpace ℝ Z]

theorem rawTopNativeImplicitGraphFirst432(ψ:E→Z)(x:E)(hψ:DifferentiableAt ℝ ψ x)(D:ℝ)(hD:1≤D)
    (hB:‖fderiv ℝ ψ x‖≤D):
    ‖iteratedFDeriv ℝ 1 (fun a:E=>(a,ψ a)) x‖≤D:=by
  apply ContinuousMultilinearMap.opNorm_le_bound (by linarith)
  intro v
  rw [iteratedFDeriv_one_apply]
  have hd:HasFDerivAt (fun a:E=>(a,ψ a))
      ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ ψ x)) x:=(hasFDerivAt_id x).prodMk hψ.hasFDerivAt
  rw [hd.fderiv]
  change max ‖v 0‖ ‖fderiv ℝ ψ x (v 0)‖≤D*∏j:Fin 1,‖v j‖
  rw [Fin.prod_univ_one]
  apply max_le
  · exact (le_mul_of_one_le_left (norm_nonneg _) hD)
  · exact ((fderiv ℝ ψ x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))

theorem rawTopNativeImplicitGraphHigher432(ψ:E→Z)(x:E)(k:ℕ)(hk:2≤k)(hψ:ContDiffAt ℝ k ψ x)
    (D:ℝ)(hD:0≤D)(hB:‖iteratedFDeriv ℝ k ψ x‖≤D):
    ‖iteratedFDeriv ℝ k (fun a:E=>(a,ψ a)) x‖≤D:=by
  apply ContinuousMultilinearMap.opNorm_le_bound hD
  intro v
  rw [rawTopNativeImplicitGraphHigherRead432 ψ x k hk hψ v]
  change max ‖(0:E)‖ ‖iteratedFDeriv ℝ k ψ x v‖≤D*∏j:Fin k,‖v j‖
  simp only [norm_zero,max_eq_right (norm_nonneg _)]
  exact ((iteratedFDeriv ℝ k ψ x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hB (by positivity))

theorem rawTopNativeImplicitGraphUniformOrder432(K:ℕ)(C H:ℝ)(hC:0≤C)(hH:0≤H):
    ∃B:ℝ,1≤B∧∀(E Z:Type)[NormedAddCommGroup E][NormedSpace ℝ E]
      [NormedAddCommGroup Z][NormedSpace ℝ Z],∀(Y:E×Z→Z)(ψ:E→Z)(x:E),
      ContDiffAt ℝ K ψ x→ContDiffAt ℝ K Y (x,ψ x)→
      (fun a=>Y (a,ψ a))=ᶠ[𝓝 x] (fun _=>0)→
      (∀j:ℕ,1≤j→j≤K→‖iteratedFDeriv ℝ j Y (x,ψ x)‖≤C)→
      (∀z:Z,‖z‖≤H*‖fderiv ℝ Y (x,ψ x) (0,z)‖)→
      ∀k:ℕ,1≤k→k≤K→‖iteratedFDeriv ℝ k (fun a:E=>(a,ψ a)) x‖≤B:=by
  induction K with
  | zero=>
    exact ⟨1,le_rfl,fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ k hk1 hk=>by omega⟩
  | succ K ih=>
    obtain ⟨B,hB,hPrev⟩:=ih
    let D:=max (max B (H*C)) (H*((Fintype.card (OrderedFinpartition (K+1)):ℝ)*C*B^(K+1)))
    have hD:1≤D:=hB.trans ((le_max_left _ _).trans (le_max_left _ _))
    refine ⟨D,hD,?_⟩
    intro E Z _ _ _ _ Y ψ x hψ hY hEq hYcap hLower k hk1 hk
    have hP(j:ℕ)(hj1:1≤j)(hj:j≤K):‖iteratedFDeriv ℝ j (fun a:E=>(a,ψ a)) x‖≤B:=
      hPrev E Z Y ψ x (hψ.of_le (by simp)) (hY.of_le (by simp)) hEq
        (fun j hj1 hj=>hYcap j hj1 (by omega)) hLower j hj1 hj
    by_cases hj:k≤K
    · exact (hP k hk1 hj).trans ((le_max_left _ _).trans (le_max_left _ _))
    have he:k=K+1:=by omega
    subst k
    by_cases hK:K=0
    · subst K
      have hψ':DifferentiableAt ℝ ψ x:=hψ.differentiableAt (by simp)
      have hY':DifferentiableAt ℝ Y (x,ψ x):=hY.differentiableAt (by simp)
      have hY':‖fderiv ℝ Y (x,ψ x)‖≤C:=by
        have hh:=hYcap 1 (by simp) (by simp)
        simpa only [←norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] using hh
      have hψcap:=rawTopNativeImplicitFirstPrice432 Y ψ x hψ' (hY.differentiableAt (by simp)) hEq C H hC hH hY' hLower
      exact rawTopNativeImplicitGraphFirst432 ψ x hψ' D hD (hψcap.trans ((le_max_right _ _).trans (le_max_left _ _)))
    have hk2:2≤K+1:=by omega
    have hψcap:=rawTopNativeImplicitHigherStep432 Y ψ x (K+1) hk2 hψ hY hEq C H B hC hH hB hYcap
      (fun j hj1 hj=>hP j hj1 (by omega)) hLower
    exact rawTopNativeImplicitGraphHigher432 ψ x (K+1) hk2 hψ D (by linarith) (hψcap.trans (le_max_right _ _))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeImplicitGraphUniformOrder432
