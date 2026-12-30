import CyclicCommutant
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Algebra.Star.Subalgebra

open Set
open scoped InnerProductSpace ComplexConjugate
namespace DotD12Canonical

variable {K : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (A : StarSubalgebra ℂ (K →L[ℂ] K)) (ω : K)

def eval : A →ₗ[ℂ] K where
  toFun a := (a : K →L[ℂ] K) ω
  map_add' := by intro a b; rfl
  map_smul' := by intro c a; rfl

noncomputable def adjEval : A →ₛₗ[starRingEnd ℂ] K where
  toFun a := (star (a : K →L[ℂ] K)) ω
  map_add' := by intro a b; simp
  map_smul' := by intro c a; simp

/-- Commutativity gives equality of the original and adjoint word norms. -/
theorem adjEval_norm (hc : ∀ a b : A, Commute (a : K →L[ℂ] K) (b : K →L[ℂ] K))
    (a : A) : ‖adjEval A ω a‖ = ‖eval A ω a‖ := by
  let T := (a : K →L[ℂ] K)
  have h : T * T.adjoint = T.adjoint * T := (hc a (star a)).eq
  have h₁ : ⟪T.adjoint ω,T.adjoint ω⟫_ℂ = ⟪ω,T (T.adjoint ω)⟫_ℂ := by
    simpa only [ContinuousLinearMap.adjoint_adjoint] using
      (T.adjoint.adjoint_inner_right ω (T.adjoint ω)).symm
  have h₂ : ⟪T ω,T ω⟫_ℂ = ⟪ω,T.adjoint (T ω)⟫_ℂ :=
    (T.adjoint_inner_right ω (T ω)).symm
  have he := congrArg (fun X : K →L[ℂ] K => X ω) h
  have hh : ⟪T.adjoint ω,T.adjoint ω⟫_ℂ = ⟪T ω,T ω⟫_ℂ := by
    rw [h₁,h₂]
    exact congrArg (fun v : K => ⟪ω,v⟫_ℂ) he
  have hr := congrArg (RCLike.re (K := ℂ)) hh
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hr
  change ‖T.adjoint ω‖ = ‖T ω‖
  nlinarith [norm_nonneg (T.adjoint ω), norm_nonneg (T ω)]

/-- Extend the adjoint-word rule through all cyclic word relations. -/
noncomputable def conjugation : K →SL[starRingEnd ℂ] K :=
  (adjEval A ω).extendOfNorm (eval A ω)

theorem conjugation_eval (hd : DenseRange (eval A ω))
    (hc : ∀ a b : A, Commute (a : K →L[ℂ] K) (b : K →L[ℂ] K))
    (a : A) : conjugation A ω (eval A ω a) = adjEval A ω a := by
  apply LinearMap.extendOfNorm_eq hd
  refine ⟨1, fun b => ?_⟩
  rw [adjEval_norm A ω hc, one_mul]

theorem conjugation_involutive (hd : DenseRange (eval A ω))
    (hc : ∀ a b : A, Commute (a : K →L[ℂ] K) (b : K →L[ℂ] K)) :
    Function.Involutive (conjugation A ω) := by
  let J := conjugation A ω
  intro v
  have hm : ∀ x ∈ Set.range (eval A ω), J (J x) = x := by
    intro x hx
    obtain ⟨a,rfl⟩ := hx
    rw [conjugation_eval A ω hd hc]
    have hstar : adjEval A ω a = eval A ω (star a) := rfl
    rw [hstar, conjugation_eval A ω hd hc]
    change (star (star (a : K →L[ℂ] K))) ω = (a : K →L[ℂ] K) ω
    rw [star_star]
  exact hd.induction hm (isClosed_eq (J.continuous.comp J.continuous) continuous_id) v

theorem conjugation_fixes_vacuum (hd : DenseRange (eval A ω))
    (hc : ∀ a b : A, Commute (a : K →L[ℂ] K) (b : K →L[ℂ] K)) :
    conjugation A ω ω = ω := by
  have h := conjugation_eval A ω hd hc (1 : A)
  simpa [eval, adjEval] using h

end DotD12Canonical
#print axioms DotD12Canonical.adjEval_norm
#print axioms DotD12Canonical.conjugation_eval
#print axioms DotD12Canonical.conjugation_involutive
#print axioms DotD12Canonical.conjugation_fixes_vacuum

namespace DotD12Canonical
variable {K : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (A : StarSubalgebra ℂ (K →L[ℂ] K)) (ω : K)

/-- The exact antiunitary pairing first on cyclic words and then on
both variables by their continuity. -/
theorem conjugation_inner (hd : DenseRange (eval A ω))
    (hc : ∀ a b : A, Commute (a : K →L[ℂ] K) (b : K →L[ℂ] K)) :
    ∀ u v, ⟪conjugation A ω u, conjugation A ω v⟫_ℂ = star ⟪u,v⟫_ℂ := by
  let J := conjugation A ω
  have hwords : ∀ a b : A, ⟪J (eval A ω a), J (eval A ω b)⟫_ℂ =
      star ⟪eval A ω a,eval A ω b⟫_ℂ := by
    intro a b
    rw [conjugation_eval A ω hd hc, conjugation_eval A ω hd hc]
    change ⟪(a : K →L[ℂ] K).adjoint ω, (b : K →L[ℂ] K).adjoint ω⟫_ℂ =
      (starRingEnd ℂ) ⟪(a : K →L[ℂ] K) ω, (b : K →L[ℂ] K) ω⟫_ℂ
    rw [inner_conj_symm, (a : K →L[ℂ] K).adjoint_inner_left,
      ← (b : K →L[ℂ] K).adjoint_inner_right]
    have hh := congrArg (fun X : K →L[ℂ] K => X ω) (hc a (star b)).eq
    exact congrArg (fun x : K => ⟪ω,x⟫_ℂ) hh
  have hrow : ∀ a : A, ∀ v, ⟪J (eval A ω a), J v⟫_ℂ =
      star ⟪eval A ω a,v⟫_ℂ := by
    intro a v
    have hm : ∀ x ∈ Set.range (eval A ω),
        ⟪J (eval A ω a), J x⟫_ℂ = star ⟪eval A ω a,x⟫_ℂ := by
      intro x hx
      obtain ⟨b,rfl⟩ := hx
      exact hwords a b
    have hclosed : IsClosed {v : K | ⟪J (eval A ω a), J v⟫_ℂ =
        star ⟪eval A ω a,v⟫_ℂ} := by
      exact isClosed_eq (continuous_const.inner J.continuous)
        (continuous_star.comp (continuous_const.inner continuous_id))
    exact hd.induction hm hclosed v
  intro u v
  have hm : ∀ x ∈ Set.range (eval A ω),
      ⟪J x,J v⟫_ℂ = star ⟪x,v⟫_ℂ := by
    intro x hx
    obtain ⟨a,rfl⟩ := hx
    exact hrow a v
  have hclosed : IsClosed {u : K | ⟪J u,J v⟫_ℂ = star ⟪u,v⟫_ℂ} := by
    exact isClosed_eq (J.continuous.inner continuous_const)
      (continuous_star.comp (continuous_id.inner continuous_const))
  exact hd.induction hm hclosed u

/-- Conjugation implements adjoints of the commutative star algebra
on the whole ground space. -/
theorem conjugation_word (hd : DenseRange (eval A ω))
    (hc : ∀ a b : A, Commute (a : K →L[ℂ] K) (b : K →L[ℂ] K)) :
    ∀ a : A, ∀ v, conjugation A ω ((a : K →L[ℂ] K) v) =
      (a : K →L[ℂ] K).adjoint (conjugation A ω v) := by
  let J := conjugation A ω
  intro a v
  have hm : ∀ x ∈ Set.range (eval A ω), J ((a : K →L[ℂ] K) x) =
      (a : K →L[ℂ] K).adjoint (J x) := by
    intro x hx
    obtain ⟨b,rfl⟩ := hx
    have hab : (a : K →L[ℂ] K) (eval A ω b) = eval A ω (a*b) := rfl
    rw [hab, conjugation_eval A ω hd hc, conjugation_eval A ω hd hc]
    change (star ((a : K →L[ℂ] K) * (b : K →L[ℂ] K))) ω =
      (star (a : K →L[ℂ] K)) ((star (b : K →L[ℂ] K)) ω)
    rw [star_mul]
    have h := (hc (star b) (star a)).eq
    change (star (b : K →L[ℂ] K) * star (a : K →L[ℂ] K)) ω = _
    exact congrArg (fun T : K →L[ℂ] K => T ω) h
  exact hd.induction hm
    (isClosed_eq (J.continuous.comp (a : K →L[ℂ] K).continuous)
      ((a : K →L[ℂ] K).adjoint.continuous.comp J.continuous)) v

end DotD12Canonical
#print axioms DotD12Canonical.conjugation_inner
#print axioms DotD12Canonical.conjugation_word

namespace DotD12Canonical
variable {K : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (A : StarSubalgebra ℂ (K →L[ℂ] K)) (ω : K)

/-- The commutant of the actual commutative cyclic star subalgebra is
abelian, with the canonical conjugation constructed rather than assumed. -/
theorem canonical_commutant_abelian (hd : DenseRange (eval A ω))
    (hc : ∀ a b : A, Commute (a : K →L[ℂ] K) (b : K →L[ℂ] K))
    (T S : K →L[ℂ] K)
    (hT : ∀ a : A, ∀ v, T ((a : K →L[ℂ] K) v) = (a : K →L[ℂ] K) (T v))
    (hS : ∀ a : A, ∀ v, S ((a : K →L[ℂ] K) v) = (a : K →L[ℂ] K) (S v)) :
    Commute T S :=
  DotD12Cyclic.cyclic_commutant_abelian (fun a : A => (a : K →L[ℂ] K)) ω
    (conjugation A ω) hd (conjugation A ω).continuous
    (conjugation_involutive A ω hd hc) (conjugation_inner A ω hd hc)
    (conjugation_word A ω hd hc) (conjugation_fixes_vacuum A ω hd hc)
    T S hT hS

end DotD12Canonical
#print axioms DotD12Canonical.canonical_commutant_abelian
