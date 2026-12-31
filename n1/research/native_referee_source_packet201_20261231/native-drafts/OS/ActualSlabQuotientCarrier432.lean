import ActualAlternatingSlabWords432
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Actual word-core quotient carrier for the slab insertion.
The reflected adjoint identity, on the same selected Gram
functional, forces well-definedness of both unbounded linear
insertions on null classes before their norm is estimated. -/
namespace TargetReconstruction.Reconstruction.ActualSelected
open Paper Complex
open scoped BigOperators InnerProductSpace ComplexConjugate
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Explicit factorization through the actual surjective word read.
The input kernel inclusion is proved from the adjoint below. -/
private theorem factorThroughRead {F : Type} [AddCommGroup F] [Module ℂ F]
    (read L : F →ₗ[ℂ] H) (hs : Function.Surjective read)
    (hk : ∀ x,read x=0→L x=0) :
    ∃ A : H →ₗ[ℂ] H, ∀ x,A (read x)=L x := by
  let choice (v : H) := Classical.choose (hs v)
  have hc (v : H) : read (choice v)=v := Classical.choose_spec (hs v)
  have same (a b : F) (h : read a=read b) : L a=L b := by
    have hz := hk (a-b) (by rw [map_sub,h,sub_self])
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  let A : H →ₗ[ℂ] H :=
    { toFun := fun v=>L (choice v)
      map_add' := by
        intro x y
        change L (choice (x+y))=L (choice x)+L (choice y)
        rw [←map_add]
        apply same
        rw [hc,map_add,hc,hc]
      map_smul' := by
        intro c x
        change L (choice (c • x))=c • L (choice x)
        rw [←map_smul]
        apply same
        rw [hc,map_smul,hc] }
  refine ⟨A,?_⟩
  intro x
  apply same
  exact hc (read x)

/-- If the two literal append operations are reflected adjoints
on free finite words, each sends the null kernel to zero.
Both descend to linear maps on the actual carrier. -/
theorem actualAdjointDescends
    {F : Type} [AddCommGroup F] [Module ℂ F]
    (read L Lstar : F →ₗ[ℂ] H) (hread : Function.Surjective read)
    (pair : ∀ x y : F, ⟪L x,read y⟫_ℂ=⟪read x,Lstar y⟫_ℂ) :
    ∃ A Astar : H →ₗ[ℂ] H, (∀ x,A (read x)=L x) ∧
      (∀ x,Astar (read x)=Lstar x) ∧ ∀ x y,⟪A x,y⟫_ℂ=⟪x,Astar y⟫_ℂ := by
  have hk (x : F) (hx : read x=0) : L x=0 := by
    obtain ⟨y,hy⟩ := hread (L x)
    have h := pair x y
    rw [hx,hy,inner_zero_left] at h
    exact inner_self_eq_zero.mp h
  have hks (y : F) (hy : read y=0) : Lstar y=0 := by
    obtain ⟨x,hx⟩ := hread (Lstar y)
    have h := pair x y
    rw [hy,hx,inner_zero_right] at h
    exact inner_self_eq_zero.mp h.symm
  obtain ⟨A,hA⟩ := factorThroughRead read L hread hk
  obtain ⟨Astar,hAstar⟩ := factorThroughRead read Lstar hread hks
  refine ⟨A,Astar,hA,hAstar,?_⟩
  intro x y
  obtain ⟨p,rfl⟩ := hread x
  obtain ⟨q,rfl⟩ := hread y
  rw [hA,hAstar]
  exact pair p q

/-- Literal actual word carrier: admitted words are the fixed
strict Past profiles; the append operations preserve them. The
basis identity is original Operators §3 reflection+translation,
on the SAME selected G. It implies well-definedness on finite
linear relations, not only one word. -/
theorem actualSlabOperatorsFromGram
    (G : Points V) (vec : Word V→H) (shift refl : Word V→Word V)
    (a astar : V×Test) (ok : Word V→Prop)
    (ha : ∀ w,ok w→ok (a::shift w))
    (hs : ∀ w,ok w→ok (astar::shift w))
    (hGram : ∀ u w,ok u→ok w→⟪vec u,vec w⟫_ℂ=value G (refl u++w))
    (basisAdj : ∀ u w,ok u→ok w→
      value G (refl (a::shift u)++w) =
        value G (refl u++astar::shift w))
    (span : Function.Surjective
      (Finsupp.linearCombination ℂ (fun w : {w : Word V // ok w}=>vec w.val))) :
    ∃ A Astar : H →ₗ[ℂ] H,
      (∀ u,ok u→A (vec u)=vec (a::shift u)) ∧
      (∀ u,ok u→Astar (vec u)=vec (astar::shift u)) ∧
      ∀ x y,⟪A x,y⟫_ℂ=⟪x,Astar y⟫_ℂ := by
  classical
  let I := {w : Word V // ok w}
  let read : (I→₀ℂ)→ₗ[ℂ] H :=
    Finsupp.linearCombination ℂ (fun w=>vec w.val)
  let L : (I→₀ℂ)→ₗ[ℂ] H :=
    Finsupp.linearCombination ℂ (fun w=>vec (a::shift w.val))
  let Lstar : (I→₀ℂ)→ₗ[ℂ] H :=
    Finsupp.linearCombination ℂ (fun w=>vec (astar::shift w.val))
  have hp (x y : I→₀ℂ) : ⟪L x,read y⟫_ℂ=⟪read x,Lstar y⟫_ℂ := by
    simp only [L,read,Lstar,Finsupp.linearCombination_apply,Finsupp.sum,
      sum_inner,inner_sum,inner_smul_left,inner_smul_right]
    refine Finset.sum_congr rfl fun u _=>Finset.sum_congr rfl fun w _=>?_
    rw [hGram _ _ (ha _ u.2) w.2,hGram _ _ u.2 (hs _ w.2),
      basisAdj _ _ u.2 w.2]
  obtain ⟨A,Astar,hA,hAstar,hadj⟩ := actualAdjointDescends read L Lstar span hp
  refine ⟨A,Astar,?_,?_,hadj⟩
  · intro u hu
    simpa only [read,L,Finsupp.linearCombination_single,one_smul] using
      hA (Finsupp.single (⟨u,hu⟩:I) 1)
  · intro u hu
    simpa only [read,Lstar,Finsupp.linearCombination_single,one_smul] using
      hAstar (Finsupp.single (⟨u,hu⟩:I) 1)

end
end TargetReconstruction.Reconstruction.ActualSelected
#print axioms TargetReconstruction.Reconstruction.ActualSelected.actualAdjointDescends
#print axioms TargetReconstruction.Reconstruction.ActualSelected.actualSlabOperatorsFromGram
