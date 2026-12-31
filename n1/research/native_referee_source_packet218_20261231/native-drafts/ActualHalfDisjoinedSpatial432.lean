import ActualHalfDisjoinedContinuity432

/-! Actual spatial translation of the admitted selected smeared
words extends as a unitary motion on their algebraic range.
No spacetime spectrum, full rotations or point function invoked. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex Filter
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {E : Type} [AddCommGroup E]

/-- The actual spatial shift and its negative are adjoints on the
selected reflected Gram (spatial translation commutes with reflection). -/
theorem actualHalfSpatialDescends
    (W : Word V→ℂ) (vec : Word V→H) (refl : Word V→Word V)
    (shift : E→Word V→Word V) (a : E)
    (hshift : ∀ a w,HalfDisjoined w→HalfDisjoined (shift a w))
    (hGram : ∀ u v,HalfDisjoined u→HalfDisjoined v→⟪vec u,vec v⟫_ℂ=W (refl u++v))
    (hMove : ∀ u v,HalfDisjoined u→HalfDisjoined v→
      W (refl (shift a u)++v)=W (refl u++shift (-a) v))
    (span : Function.Surjective
      (Finsupp.linearCombination ℂ (fun w : HalfDisjoinedWord (V:=V)=>vec w.val))) :
    ∃ A Astar : H→ₗ[ℂ] H,
      (∀ w,HalfDisjoined w→A (vec w)=vec (shift a w)) ∧
      (∀ w,HalfDisjoined w→Astar (vec w)=vec (shift (-a) w)) ∧
      ∀ x y,⟪A x,y⟫_ℂ=⟪x,Astar y⟫_ℂ := by
  classical
  let I := HalfDisjoinedWord (V:=V)
  let read : (I→₀ℂ)→ₗ[ℂ] H := Finsupp.linearCombination ℂ (fun w=>vec w.val)
  let L : (I→₀ℂ)→ₗ[ℂ] H := Finsupp.linearCombination ℂ (fun w=>vec (shift a w.val))
  let M : (I→₀ℂ)→ₗ[ℂ] H := Finsupp.linearCombination ℂ (fun w=>vec (shift (-a) w.val))
  have hp (x y : I→₀ℂ) : ⟪L x,read y⟫_ℂ=⟪read x,M y⟫_ℂ := by
    simp only [L,read,M,Finsupp.linearCombination_apply,Finsupp.sum,
      sum_inner,inner_sum,inner_smul_left,inner_smul_right]
    refine Finset.sum_congr rfl fun u _=>Finset.sum_congr rfl fun v _=>?_
    rw [hGram _ _ (hshift _ _ u.2) v.2,hGram _ _ u.2 (hshift _ _ v.2),
      hMove _ _ u.2 v.2]
  obtain ⟨A,B,hA,hB,hab⟩ :=
    TargetReconstruction.Reconstruction.ActualSelected.actualAdjointDescends read L M span hp
  refine ⟨A,B,?_,?_,hab⟩
  · intro w hw
    simpa only [read,L,Finsupp.linearCombination_single,one_smul] using
      hA (Finsupp.single (⟨w,hw⟩:I) 1)
  · intro w hw
    simpa only [read,M,Finsupp.linearCombination_single,one_smul] using
      hB (Finsupp.single (⟨w,hw⟩:I) 1)

/-- Literal spatial group action by norm-preserving linear maps
on the actual selected finite word carrier. -/
theorem actualHalfSpatialGroup
    (W : Word V→ℂ) (vec : Word V→H) (refl : Word V→Word V)
    (shift : E→Word V→Word V)
    (hshift : ∀ a w,HalfDisjoined w→HalfDisjoined (shift a w))
    (shift0 : ∀ w,shift 0 w=w)
    (shiftAdd : ∀ a b w,shift (a+b) w=shift a (shift b w))
    (hGram : ∀ u v,HalfDisjoined u→HalfDisjoined v→⟪vec u,vec v⟫_ℂ=W (refl u++v))
    (hMove : ∀ a u v,HalfDisjoined u→HalfDisjoined v→
      W (refl (shift a u)++v)=W (refl u++shift (-a) v))
    (span : Function.Surjective
      (Finsupp.linearCombination ℂ (fun w : HalfDisjoinedWord (V:=V)=>vec w.val))) :
    ∃ U : E→H→ₗ[ℂ] H,
      (∀ a w,HalfDisjoined w→U a (vec w)=vec (shift a w)) ∧
      (∀ a x y,⟪U a x,y⟫_ℂ=⟪x,U (-a) y⟫_ℂ) ∧
      U 0=1 ∧ (∀ a b,U (a+b)=U a*U b) ∧
      (∀ a x,‖U a x‖=‖x‖) := by
  classical
  choose U B hU hB hAdj using fun a=>actualHalfSpatialDescends W vec refl shift a
    hshift hGram (hMove a) span
  have extWord (A B : H→ₗ[ℂ] H)
      (h : ∀ w,HalfDisjoined w→A (vec w)=B (vec w)) : A=B := by
    ext x
    obtain ⟨m,c,w,hw,rfl⟩ := actualFiniteHalfDisjoinedRepresentation vec span x
    simp only [map_sum,map_smul,h _ (hw _)]
  have hAdj' (a : E) (x y : H) : ⟪U a x,y⟫_ℂ=⟪x,U (-a) y⟫_ℂ := by
    have hEq : B a=U (-a) := by
      apply extWord
      intro w hw
      rw [hB _ _ hw,hU _ _ hw]
    rw [←hEq]
    exact hAdj a x y
  have hzero : U 0=1 := by
    apply extWord
    intro w hw
    rw [hU _ _ hw,shift0]
    rfl
  have hadd (a b : E) : U (a+b)=U a*U b := by
    apply extWord
    intro w hw
    rw [hU _ _ hw,shiftAdd,LinearMap.mul_apply,hU _ _ hw,hU _ _ (hshift _ _ hw)]
  refine ⟨U,hU,hAdj',hzero,hadd,?_⟩
  intro a x
  have hinv : U (-a) (U a x)=x := by
    change (U (-a)*U a) x=x
    rw [←hadd,neg_add_cancel,hzero]
    rfl
  have hsq : ‖U a x‖^2=‖x‖^2 := by
    rw [norm_sq_eq_re_inner,norm_sq_eq_re_inner,hAdj',hinv]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualHalfSpatialDescends
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualHalfSpatialGroup
