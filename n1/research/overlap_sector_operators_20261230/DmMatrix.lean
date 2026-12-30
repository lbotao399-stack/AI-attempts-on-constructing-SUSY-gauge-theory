import DmRiesz

/-!
# Recovering the weak commutant from the matrix elements
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
namespace DominatedState
variable {T : Theory}

variable {F : localPoly T →ₗ[ℂ] ℂ} {c : ℝ} {B C : T.H →L[ℂ] T.H}


def Moments (s : Seed T) (F : localPoly T →ₗ[ℂ] ℂ) (B : T.H →L[ℂ] T.H) : Prop :=
  ∀ A D : localPoly T, ⟪vac T D,B (vac T A)⟫_ℂ = ker s F D A

theorem unique_moments (s : Seed T) (h : Moments s F B) (k : Moments s F C) :
    B = C := by
  have a : (B : T.H → T.H) ∘ vac T = (C : T.H → T.H) ∘ vac T := by
    funext A
    exact separate s (fun D => (h A D).trans (k A D).symm)
  exact DFunLike.coe_injective ((dense_vac s).equalizer B.continuous C.continuous a)

theorem positive (s : Seed T) (h : Domination T F c) (p : ‖B‖ ≤ c)
    (k : Moments s F B) : Interval T B c := by
  refine ⟨unique_moments s ?_ k,p,?_⟩
  · intro A D
    rw [ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm,k D A,sym s h]
  · intro v
    apply (dense_vac s).induction_on
      (p := fun y => 0 ≤ (⟪y,B y⟫_ℂ).re ∧ (⟪y,B y⟫_ℂ).re ≤ c * ‖y‖ ^ 2) v
    · have f : Continuous (fun y : T.H => (⟪y,B y⟫_ℂ).re) := by fun_prop
      have g : Continuous (fun y : T.H => c * ‖y‖ ^ 2) := by fun_prop
      exact (isClosed_le (continuous_const (y := (0:ℝ))) f).inter (isClosed_le f g)
    · intro A
      rw [k]
      exact (quad s h A).2

theorem represents (s : Seed T) (k : Moments s F B) : Represents T F B := by
  intro A
  let I : localPoly T := ⟨1,unit_poly T⟩
  have u : (rev s I).val = 1 := (rev_adj s I).unique (fun _ _ => rfl)
  have e : times (rev s I) A = A := Subtype.ext (by change (rev s I).val * A.val = _;rw [u,one_mul])
  have j := k A I
  rw [ker,e] at j
  exact j.symm

theorem commutes (s : Seed T) (k : Moments s F B) : Single T B := by
  apply one_test s
  intro Y p D d v hv w hw
  obtain ⟨X,q,rfl⟩ := (vector_iff _).mp hv
  obtain ⟨Z,r,rfl⟩ := (vector_iff _).mp hw
  let a : localPoly T := ⟨X,q⟩
  let b : localPoly T := ⟨Z,r⟩
  let y : localPoly T := ⟨Y,p⟩
  have h : D = (rev s y).val := IsAdj.unique (T := T) (X := Y) d (rev_adj s y)
  rw [h]
  change ⟪vac T b,B (vac T (times y a))⟫_ℂ =
    ⟪vac T (times (rev s y) b),B (vac T a)⟫_ℂ
  rw [k,k,ker,ker]
  have e : (rev s (times (rev s y) b)).val = (rev s b).val * y.val :=
    (rev_adj s _).unique ((rev_adj s y).symm.mul (rev_adj s b))
  apply congrArg F
  apply Subtype.ext
  change (rev s b).val * (y.val * a.val) = (rev s (times (rev s y) b)).val * a.val
  rw [e,mul_assoc]

#print axioms DominatedState.Moments
#print axioms DominatedState.unique_moments
#print axioms DominatedState.positive
#print axioms DominatedState.represents
#print axioms DominatedState.commutes
end DominatedState
