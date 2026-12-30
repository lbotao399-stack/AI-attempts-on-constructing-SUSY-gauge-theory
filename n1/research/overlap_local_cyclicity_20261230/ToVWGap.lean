import ToVWRiesz
import FdDomainAdjoint

/-! Semigroup composition on the two gaps and regularity at every energy order. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory ChiralValues InsertionEstimate FieldReconstruction
namespace SharpCyclic
variable {T : Theory} {B : T.U.BorelCalculus} {A : MatrixForm T}
  {Z : T.L} {f : Test} {s t : ℝ} {R : T.H →L[ℂ] T.H}

theorem increase : IncreaseClaim := by
  intro T B A Z f s t R h k r u v j l
  intro x y a b p q
  rw [(heat_semigroup B).2.2 _ _ h.le j.le,ContinuousLinearMap.mul_apply] at p
  rw [(heat_semigroup B).2.2 _ _ k.le l.le,ContinuousLinearMap.mul_apply] at q
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,← heat_symm B l]
  exact r _ _ a b p q

theorem split (b : SharpBound A) (h : 0 < s) (k : 0 < t) (r : Sandwich B A Z f s t R) :
    ∃ L : T.H →L[ℂ] T.H, R = B.read (heat (t/2)) * L := by
  obtain ⟨U,d,-⟩ := sandwich B b Z f (half_pos h) (half_pos k)
  have g := increase (half_pos h) (half_pos k) d (half_pos h) (half_pos k)
  rw [add_halves,add_halves] at g
  exact ⟨U * B.read (heat (s/2)),(sandwich_unique h k r g).trans (mul_assoc _ _ _)⟩

theorem regularized (b : SharpBound A) (h : 0 < s) (k : 0 < t)
    (r : Sandwich B A Z f s t R) : Regularized T R := by
  obtain ⟨L,rfl⟩ := split b h k r
  obtain ⟨a,d⟩ := smoothing B _ (half_pos k)
  refine ⟨fun x => a (L x),fun n => ?_⟩
  obtain ⟨C,c,p⟩ := d n
  refine ⟨C * ‖L‖,mul_nonneg c (norm_nonneg _),fun x v hv => ?_⟩
  rw [mul_assoc]
  exact (p (L x) v hv).trans (mul_le_mul_of_nonneg_left (L.le_opNorm x) c)

#print axioms SharpCyclic.increase
#print axioms SharpCyclic.split
#print axioms SharpCyclic.regularized
end SharpCyclic
