import ChargeLimit.Motion
import ChargeLimit.Extension
import ChargeLimit.FieldNumbers

/-! The only new scalar test is invariance of pairings of words.
The group law, surjectivity and field covariance follow. -/
noncomputable section
open Paper Matrix
open scoped InnerProductSpace
namespace ChargeLimit.GNS
open Physical Physical.Frames

def Invariant (K : MatrixEntry) : Prop :=
  ∀ a A u v, gram K (basisMotion a A u) (basisMotion a A v) = K u v

namespace Space
variable {K : MatrixEntry} (R : Space K) (h : Invariant K)

include R h in
lemma preserves (a : X) (A : Spin) : Matches K K (motion a A) := by
  intro u v
  rw [← R.pairing,← R.pairing]
  refine extends_pair (A:=R.embed.comp (motion a A)) (B:=R.embed.comp (motion a A))
    (C:=R.embed) (D:=R.embed) ?_ u v
  intro b c
  simp only [LinearMap.comp_apply,motion_ket,R.pairing,gram_ket,h a A]

def U (h : Invariant K) (a : X) (A : Spin) : R.H ≃ₗᵢ[ℂ] R.H :=
  R.unitary R (R.preserves h a A) (motion_onto a A)

lemma U_embed (a : X) (A : Spin) (v : Formal) :
    R.U h a A (R.embed v) = R.embed (motion a A v) :=
  R.unitary_embed R (R.preserves h a A) (motion_onto a A) v

lemma U_one : R.U h 0 1 = .refl ℂ R.H := by
  ext u
  refine R.dense.induction_on u (isClosed_eq (R.U h 0 1).continuous continuous_id) ?_
  intro v
  rw [U_embed,motion_one]
  rfl

lemma U_mul (a b : X) (A B : Spin) : R.U h (event a A b) (A*B) =
    (R.U h b B).trans (R.U h a A) := by
  ext u
  refine R.dense.induction_on u (isClosed_eq (R.U h _ _).continuous
    ((R.U h b B).trans (R.U h a A)).continuous) ?_
  intro v
  rw [LinearIsometryEquiv.trans_apply,U_embed,U_embed,U_embed,motion_mul]

lemma U_domain (a : X) (A : Spin) (ψ : R.H) (hψ : ψ ∈ R.domain) :
    R.U h a A ψ ∈ R.domain := by
  obtain ⟨v,rfl⟩ := hψ
  rw [U_embed]
  exact (R.vector _).property

end Space

namespace Space
variable {m : Word → ℂ} (R : Space (entry m)) (h : Invariant (entry m))

lemma U_vacuum (a : X) (A : Spin) : R.U h a A R.Ω = R.Ω := by
  rw [Ω,vector_val,U_embed,motion_ket,basisMotion]

lemma U_covariant (a : X) (A : Spin) (l : Paper.Field) (f g : Test) (ψ χ : R.domain)
    (hg : ∀ x, g (event a A x) = f x) (he : R.U h a A ψ = χ) :
    R.U h a A (R.field l f ψ) = ∑ j, covariance A l j • (R.field j g χ:R.H) := by
  obtain ⟨v,rfl⟩ := R.onto ψ
  rw [vector_val,U_embed] at he
  have he' : χ = R.vector (motion a A v) := Subtype.ext he.symm
  simp only [he',push_unique a A hg,field_vector,vector_val,U_embed,motion_prepend,
    map_sum,map_smul]

end Space
end ChargeLimit.GNS
