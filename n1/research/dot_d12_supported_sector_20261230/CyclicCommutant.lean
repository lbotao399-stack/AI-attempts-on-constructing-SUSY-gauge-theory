import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Continuous

open Set
open scoped InnerProductSpace ComplexConjugate
namespace DotD12Cyclic

variable {K I : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A cyclic vector for the original roster is separating for its
commutant. This does not assume vacuum uniqueness. -/
theorem commutant_separating (A : I → K →L[ℂ] K) (ω : K)
    (hd : DenseRange (fun a => A a ω)) (T S : K →L[ℂ] K)
    (hT : ∀ a, T (A a ω) = A a (T ω))
    (hS : ∀ a, S (A a ω) = A a (S ω))
    (hω : T ω = S ω) : T = S := by
  ext v
  have hmem : ∀ x ∈ Set.range (fun a => A a ω), T x = S x := by
    intro x hx
    obtain ⟨a,rfl⟩ := hx
    rw [hT, hS, hω]
  exact hd.induction hmem (isClosed_eq T.continuous S.continuous) v

/-- The conjugation defined from the commutative cyclic star roster
sends a commuting operator's cyclic vector to the adjoint's vector. -/
theorem conjugation_on_commutant_vacuum
    (A : I → K →L[ℂ] K) (ω : K) (J : K → K)
    (hd : DenseRange (fun a => A a ω))
    (hJ2 : Function.Involutive J)
    (hJinner : ∀ u v, ⟪J u,J v⟫_ℂ = star ⟪u,v⟫_ℂ)
    (hJA : ∀ a, J (A a ω) = (A a).adjoint ω)
    (T : K →L[ℂ] K) (hT : ∀ a v, T (A a v) = A a (T v)) :
    J (T ω) = T.adjoint ω := by
  apply ext_inner_left ℂ
  intro v
  have hm : ∀ v ∈ Set.range (fun a => A a ω),
      ⟪v, J (T ω)⟫_ℂ = ⟪v, T.adjoint ω⟫_ℂ := by
    intro v hv
    obtain ⟨a,rfl⟩ := hv
    have he := hJinner (J (A a ω)) (T ω)
    rw [hJ2, hJA] at he
    change ⟪A a ω, J (T ω)⟫_ℂ = (starRingEnd ℂ) ⟪(A a).adjoint ω, T ω⟫_ℂ at he
    rw [inner_conj_symm, (A a).adjoint_inner_right, ← hT, ← T.adjoint_inner_right] at he
    exact he
  exact hd.induction hm
    (isClosed_eq (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)) v

/-- The same conjugation intertwines every element of the commutant
with its adjoint, using only continuity and the cyclic ground roster. -/
theorem conjugation_intertwines
    (A : I → K →L[ℂ] K) (ω : K) (J : K → K)
    (hd : DenseRange (fun a => A a ω)) (hJcont : Continuous J)
    (hJ2 : Function.Involutive J)
    (hJinner : ∀ u v, ⟪J u,J v⟫_ℂ = star ⟪u,v⟫_ℂ)
    (hJA : ∀ a v, J (A a v) = (A a).adjoint (J v))
    (hJω : J ω = ω)
    (T : K →L[ℂ] K)
    (hT : ∀ a v, T (A a v) = A a (T v))
    (hTadj : ∀ a v, T.adjoint ((A a).adjoint v) =
      (A a).adjoint (T.adjoint v)) :
    ∀ v, J (T v) = T.adjoint (J v) := by
  have hω := conjugation_on_commutant_vacuum A ω J hd hJ2 hJinner
    (fun a => by rw [hJA, hJω]) T hT
  intro v
  have hm : ∀ v ∈ Set.range (fun a => A a ω), J (T v) = T.adjoint (J v) := by
    intro v hv
    obtain ⟨a,rfl⟩ := hv
    rw [hT, hJA, hω, hJA, hTadj, hJω]
  exact hd.induction hm
    (isClosed_eq (hJcont.comp T.continuous) (T.adjoint.continuous.comp hJcont)) v

/-- If the cyclic conjugation realizes the adjoint of each commuting
operator, the commutant is itself abelian: apply the identity to a product. -/
theorem commutant_commutes_from_conjugation (J : K → K)
    (hJ2 : Function.Involutive J) (T S : K →L[ℂ] K)
    (hT : ∀ v, J (T v) = T.adjoint (J v))
    (hS : ∀ v, J (S v) = S.adjoint (J v))
    (hTS : ∀ v, J ((T*S) v) = (T*S).adjoint (J v)) :
    Commute T S := by
  have hmul (U V : K →L[ℂ] K) : (U*V).adjoint = V.adjoint*U.adjoint :=
    ContinuousLinearMap.adjoint_comp U V
  have h : T.adjoint * S.adjoint = S.adjoint * T.adjoint := by
    ext v
    have he := hTS (J v)
    change J (T (S (J v))) = _ at he
    rw [hT, hS, hJ2, hmul] at he
    exact he
  have hh := congrArg ContinuousLinearMap.adjoint h
  rw [hmul, hmul,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint] at hh
  exact hh.symm

end DotD12Cyclic
#print axioms DotD12Cyclic.commutant_separating
#print axioms DotD12Cyclic.conjugation_on_commutant_vacuum
#print axioms DotD12Cyclic.conjugation_intertwines
#print axioms DotD12Cyclic.commutant_commutes_from_conjugation

namespace DotD12Cyclic
variable {K I : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem commutant_adjoint_pair (A : I → K →L[ℂ] K)
    (T : K →L[ℂ] K) (hT : ∀ a v, T (A a v) = A a (T v)) :
    ∀ a v, T.adjoint ((A a).adjoint v) = (A a).adjoint (T.adjoint v) := by
  intro a v
  have hc : T.comp (A a) = (A a).comp T := ContinuousLinearMap.ext (hT a)
  have h := congrArg ContinuousLinearMap.adjoint hc
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp] at h
  exact congrArg (fun X : K →L[ℂ] K => X v) h.symm

/-- The commutant of the entire cyclic roster is abelian once its
canonical conjugation has been constructed. No independent adjoint or
product intertwinings are assumed of the competing commutant elements. -/
theorem cyclic_commutant_abelian
    (A : I → K →L[ℂ] K) (ω : K) (J : K → K)
    (hd : DenseRange (fun a => A a ω)) (hJcont : Continuous J)
    (hJ2 : Function.Involutive J)
    (hJinner : ∀ u v, ⟪J u,J v⟫_ℂ = star ⟪u,v⟫_ℂ)
    (hJA : ∀ a v, J (A a v) = (A a).adjoint (J v))
    (hJω : J ω = ω)
    (T S : K →L[ℂ] K)
    (hT : ∀ a v, T (A a v) = A a (T v))
    (hS : ∀ a v, S (A a v) = A a (S v)) :
    Commute T S := by
  have hTS : ∀ a v, (T*S) (A a v) = A a ((T*S) v) := by
    intro a v
    change T (S (A a v)) = A a (T (S v))
    rw [hS, hT]
  exact commutant_commutes_from_conjugation J hJ2 T S
    (conjugation_intertwines A ω J hd hJcont hJ2 hJinner hJA hJω T hT
      (commutant_adjoint_pair A T hT))
    (conjugation_intertwines A ω J hd hJcont hJ2 hJinner hJA hJω S hS
      (commutant_adjoint_pair A S hS))
    (conjugation_intertwines A ω J hd hJcont hJ2 hJinner hJA hJω (T*S) hTS
      (commutant_adjoint_pair A (T*S) hTS))

end DotD12Cyclic
#print axioms DotD12Cyclic.commutant_adjoint_pair
#print axioms DotD12Cyclic.cyclic_commutant_abelian
