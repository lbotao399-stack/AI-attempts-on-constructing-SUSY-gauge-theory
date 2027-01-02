import Step05ActualNativeSymRootedRelativePin432

/-! Complete actual anchored relative roster: fixing the last
numbered external coordinate leaves precisely k free ordered
coordinates. Bound by the complete pinned tensor mass, and the
last self distance is zero. No quotient multiplicity or repeated
slot collapse. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {R J X:Type}[Fintype R][Fintype J][DecidableEq J][PseudoMetricSpace X]
variable {k:ℕ}

theorem rawTopNativeSymRootedAnchoredMass432(r0:R→X)(j0:J→X)(ρ:ℝ)(hρ:0≤ρ)
    (T:R→(Fin (k+1)→J)→ℝ)(B:ℝ)
    (hPin:∀s:Fin (k+1),∀a:J,rawTopNativePinnedTensorMass432 r0 j0 ((((k+1:ℕ):ℝ)+1)*ρ) T s a≤B)
    (a:J):
    (∑p:Fin k→J,|rawTopNativeSymRootedCoefficient432 T (Fin.snoc p a)| *
      ∏t:Fin k,Real.exp (ρ*dist (j0 a) (j0 (p t))))≤B:=by
  classical
  let s:=Fin.last k
  let U:=fun q:Fin (k+1)→J=>if q s=a then |rawTopNativeSymRootedCoefficient432 T q| *
      rawTopNativeRelativeTensorWeight432 j0 ρ s q else 0
  let e:(Fin k→J)↪(Fin (k+1)→J):={
    toFun p:=Fin.snoc p a
    inj' :=by
      intro p q h
      funext t
      have hh:=congrFun h t.castSucc
      simpa using hh }
  have he(p:Fin k→J):U (e p)=|rawTopNativeSymRootedCoefficient432 T (Fin.snoc p a)| *
      ∏t:Fin k,Real.exp (ρ*dist (j0 a) (j0 (p t))) :=by
    unfold U e rawTopNativeRelativeTensorWeight432 s
    simp only [Function.Embedding.coeFn_mk,Fin.snoc_last,if_true,Fin.prod_univ_castSucc,
      Fin.snoc_castSucc,dist_self,mul_zero,Real.exp_zero,mul_one]
  calc
    _=∑p:Fin k→J,U (e p):=Finset.sum_congr rfl fun p _=>(he p).symm
    _=∑q∈Finset.univ.image e,U q:=by rw [Finset.sum_image (fun x _ y _ h=>e.injective h)]
    _≤∑q:Fin (k+1)→J,U q:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun q _ _=>by unfold U rawTopNativeRelativeTensorWeight432;split <;> positivity)
    _≤_:=rawTopNativeSymRootedRelativePin432 r0 j0 ρ hρ T B hPin s a
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSymRootedAnchoredMass432
