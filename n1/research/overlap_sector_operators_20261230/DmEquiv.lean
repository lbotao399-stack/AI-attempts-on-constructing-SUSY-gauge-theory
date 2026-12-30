import DmMatrix

/-!
# A two-sided representation theorem with the same domination constant
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
namespace DominatedState
variable {T : Theory}

variable {F : localPoly T →ₗ[ℂ] ℂ} {c : ℝ} {B C : T.H →L[ℂ] T.H}


theorem recover (s : Seed T) (p : Single T B) (h : Represents T F B) :
    Moments s F B := by
  intro A D
  have a := as_forms s p (rev s D).val (rev s D).2 D.val (rev_adj s D).symm
    (A.val T.Ω) ((vector_iff _).mpr ⟨_,A.2,rfl⟩) T.Ω (omega_mem T)
  exact a.symm.trans (h (times (rev s D) A)).symm

theorem dominated (s : Seed T) (p : Single T B) (q : Interval T B c) (h : Represents T F B) :
    Domination T F c := by
  intro A D d X e
  have u : X = times (rev s A) A := by
    apply Subtype.ext
    rw [e,IsAdj.unique (T := T) (X := A.val) (Y := D.val) d (rev_adj s A)]
    rfl
  have t := recover s p h A A
  rw [u,← show ⟪vac T A,B (vac T A)⟫_ℂ = F (times (rev s A) A) from t]
  refine ⟨Complex.conj_eq_iff_im.mp ?_,q.2.2 _⟩
  rw [inner_conj_symm,← ContinuousLinearMap.adjoint_inner_right,q.1]

theorem unique (s : Seed T) (p : Single T B) (q : Single T C)
    (h : Represents T F B) (k : Represents T F C) : B = C :=
  unique_moments s (recover s p h) (recover s q k)

theorem representation : Representation := by
  intro T s F c hc
  constructor
  · intro h
    obtain ⟨B,r,m⟩ := matrix s h hc
    have p := commutes s (F := F) (B := B) m
    have l := represents s (F := F) (B := B) m
    exact ⟨B,⟨p,positive s h r m,l⟩,fun C k => unique s k.1 p k.2.2 l⟩
  · rintro ⟨B,⟨p,q,h⟩,_⟩
    exact dominated s p q h

#print axioms DominatedState.recover
#print axioms DominatedState.dominated
#print axioms DominatedState.unique
#print axioms DominatedState.representation
end DominatedState
