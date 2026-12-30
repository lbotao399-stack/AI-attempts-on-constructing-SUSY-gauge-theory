import SlbGrowth
import SlbExtend
import OsPush
import OsDense

/-! The operator and its Hilbert adjoint are determined by their action
on the reflected words. No pre-existing field operator is assumed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
open OsReflection
namespace SlabFields

theorem slab : SlabClaim := by
  intro W K S k
  letI := S.normed
  letI := S.inner
  letI := S.complete
  intro A D γ g r a
  obtain ⟨F,b,e⟩ := extension S.read (S.read.comp A) S.dense g (estimate k.1 g r a)
  have p : ∀ u, F (S.read u) = S.read (A u) := e
  refine ⟨F,⟨b,p,transpose S.dense (adjoint_span k.1 r) p,?_⟩,?_⟩
  · intro u v
    rw [p,k.1]
  intro G h
  exact SlabFields.ext S.dense fun u => (h.2.1 u).trans (p u).symm

theorem iterate {W : Type} (A D : W → W) (i : W) (n : ℕ) :
    ((push D * push A)^n) (atom i) = atom ((D ∘ A)^[n] i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,ih,Module.End.mul_apply,push_atom,push_atom,
      Function.iterate_succ_apply']
    rfl

theorem words : WordClaim := by
  intro W K S k
  letI := S.normed
  letI := S.inner
  letI := S.complete
  intro A D γ g r a
  have s : Reflected K (push A) (push D) := by
    intro i j
    rw [push_atom,push_atom,on_atoms,on_atoms,r]
  have t : Growth K (push A) (push D) γ := by
    intro i
    obtain ⟨C,c⟩ := a i
    refine ⟨C,?_⟩
    simpa only [iterate,on_atoms] using c
  obtain ⟨F,⟨b,u,v,_⟩,_⟩ := slab S k (push A) (push D) γ g s t
  have e (i) : F (vector S i) = vector S (A i) := by rw [vector,u,push_atom];rfl
  refine ⟨F,⟨b,e,?_,?_⟩,?_⟩
  · intro i
    rw [vector,v,push_atom]
    rfl
  · intro i j
    rw [e,k.2.1]
  intro G h
  exact on_span S.dense fun i => (h.2.1 i).trans (e i).symm

#print axioms SlabFields.slab
#print axioms SlabFields.iterate
#print axioms SlabFields.words
end SlabFields
