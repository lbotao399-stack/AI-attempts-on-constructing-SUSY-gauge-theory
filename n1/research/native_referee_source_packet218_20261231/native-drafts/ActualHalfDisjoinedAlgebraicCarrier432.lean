import ActualHalfDisjoinedOSCore432
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.InnerProductSpace.Subspace

/-! The pre-Hilbert carrier is the actual range of the dense
selected physical word read, not a generic arbitrary H. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex
open scoped BigOperators ComplexConjugate InnerProductSpace
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Restrict the actual selected read to its (possibly nonclosed)
algebraic range, and show the literal finite word vectors span it
surjectively; the inner product remains the original selected W. -/
theorem actualHalfReadRangeCarrier
    (W : Word V→ℂ) (refl : Word V→Word V)
    (read : (HalfDisjoinedWord (V:=V)→₀ℂ)→ₗ[ℂ] H)
    (hGram : ∀ u v : HalfDisjoinedWord (V:=V),
      ⟪read (.single u 1),read (.single v 1)⟫_ℂ=W (refl u.val++v.val)) :
    ∃ vec : Word V→LinearMap.range read,
      (∀ u v,HalfDisjoined u→HalfDisjoined v→⟪vec u,vec v⟫_ℂ=W (refl u++v)) ∧
      Function.Surjective
        (Finsupp.linearCombination ℂ (fun w : HalfDisjoinedWord (V:=V)=>vec w.val)) ∧
      (∀ w : HalfDisjoinedWord (V:=V),(vec w.val : H)=read (.single w 1)) := by
  classical
  let r := read.rangeRestrict
  let vec (w : Word V) : LinearMap.range read :=
    if h : HalfDisjoined w then r (.single ⟨w,h⟩ 1) else 0
  have hv (w : HalfDisjoinedWord (V:=V)) : vec w.val=r (.single w 1) := by
    simp [vec,w.2]
  refine ⟨vec,?_,?_,?_⟩
  · intro u v hu hvv
    rw [hv ⟨u,hu⟩,hv ⟨v,hvv⟩]
    exact hGram ⟨u,hu⟩ ⟨v,hvv⟩
  · have he : Finsupp.linearCombination ℂ (fun w : HalfDisjoinedWord (V:=V)=>vec w.val)=r := by
      apply Finsupp.lhom_ext
      intro w a
      rw [Finsupp.linearCombination_single,hv,←map_smul,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [he]
    intro y
    obtain ⟨x,hx⟩ := y.2
    exact ⟨x,Subtype.ext hx⟩
  · intro w
    rw [hv]
    rfl

/-- The same algebraic read has literal finite word representatives
for the alternating-moment/long-bound theorems. No density-to-
surjectivity inference is made on the completed Hilbert space. -/
theorem actualFiniteHalfDisjoinedRepresentation
    (vec : Word V→H)
    (span : Function.Surjective
      (Finsupp.linearCombination ℂ (fun w : HalfDisjoinedWord (V:=V)=>vec w.val))) :
    ∀ ψ : H,∃ (m : ℕ) (c : Fin m→ℂ) (w : Fin m→Word V),
      (∀ i,HalfDisjoined (w i)) ∧ ψ=∑ i,c i•vec (w i) := by
  classical
  intro ψ
  obtain ⟨x,rfl⟩ := span ψ
  let e := x.support.equivFin.symm
  refine ⟨x.support.card,(fun i=>x (e i)),(fun i=>(e i).1.1),
    (fun i=>(e i).1.2),?_⟩
  rw [Finsupp.linearCombination_apply,Finsupp.sum,←Finset.sum_coe_sort,←e.sum_comp]


end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualHalfReadRangeCarrier
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualFiniteHalfDisjoinedRepresentation
