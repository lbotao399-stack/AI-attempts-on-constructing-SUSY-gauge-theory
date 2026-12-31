import ChargeLimit.Descent

/-! Extension from finite word sums, also between two realizations
of the same numerical pairings. -/
noncomputable section
open scoped InnerProductSpace
namespace ChargeLimit.GNS.Space
variable {K K' : MatrixEntry} (R : Space K) (S : Space K')

def Matches (K K' : MatrixEntry) (A : End) : Prop :=
  ∀ u v, gram K' (A u) (A v) = gram K u v

variable {A : End} (h : Matches K K' A)

include h in
lemma matching_norm (u : Formal) : ‖S.embed (A u)‖ = ‖R.embed u‖ := by
  have he := congrArg (RCLike.re (K:=ℂ)) (h u u)
  rw [← S.pairing,← R.pairing,inner_self_eq_norm_sq,inner_self_eq_norm_sq] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

def isoOn (h : Matches K K' A) : R.domain →ₗᵢ[ℂ] S.H where
  toLinearMap := S.embed.comp (A.comp R.lift)
  norm_map' u := by
    change ‖S.embed (A (R.lift u))‖ = ‖u‖
    rw [R.matching_norm S h,← R.vector_val,R.lift_spec,Submodule.norm_coe]

lemma isoOn_vector (u : Formal) : R.isoOn S h (R.vector u) = S.embed (A u) := by
  change S.embed (A (R.lift (R.vector u))) = S.embed (A u)
  rw [← sub_eq_zero,← map_sub,← map_sub,← norm_eq_zero,R.matching_norm S h,← R.vector_val,
    map_sub,R.lift_spec,sub_self,Submodule.coe_zero,norm_zero]

lemma dense_subtype : DenseRange R.domain.subtypeL := by
  apply R.dense.mono
  rintro _ ⟨u,rfl⟩
  exact ⟨R.vector u,rfl⟩

def extendL (h : Matches K K' A) : R.H →L[ℂ] S.H :=
  (R.isoOn S h).toContinuousLinearMap.extend R.domain.subtypeL

lemma extendL_embed (u : Formal) : R.extendL S h (R.embed u) = S.embed (A u) := by
  exact ((R.isoOn S h).toContinuousLinearMap.extend_eq R.dense_subtype
    R.domain.subtypeₗᵢ.isometry.isUniformInducing (R.vector u)).trans (R.isoOn_vector S h u)

def extend (h : Matches K K' A) : R.H →ₗᵢ[ℂ] S.H where
  toLinearMap := (R.extendL S h).toLinearMap
  norm_map' u := by
    change ‖R.extendL S h u‖ = ‖u‖
    refine R.dense.induction_on u (isClosed_eq (R.extendL S h).continuous.norm continuous_norm) ?_
    intro v
    rw [extendL_embed,R.matching_norm S h]

lemma extend_embed (u : Formal) : R.extend S h (R.embed u) = S.embed (A u) :=
  R.extendL_embed S h u

lemma onto_extend (ho : Function.Surjective A) : Function.Surjective (R.extend S h) := by
  intro w
  change w ∈ Set.range (R.extend S h)
  refine S.dense.induction_on w (R.extend S h).isometry.isClosedEmbedding.isClosed_range ?_
  intro u
  obtain ⟨v,rfl⟩ := ho u
  exact ⟨R.embed v,R.extend_embed S h v⟩

def unitary (h : Matches K K' A) (ho : Function.Surjective A) : R.H ≃ₗᵢ[ℂ] S.H :=
  LinearIsometryEquiv.ofSurjective (R.extend S h) (R.onto_extend S h ho)

lemma unitary_embed (ho : Function.Surjective A) (u : Formal) :
    R.unitary S h ho (R.embed u) = S.embed (A u) := R.extend_embed S h u

end ChargeLimit.GNS.Space
