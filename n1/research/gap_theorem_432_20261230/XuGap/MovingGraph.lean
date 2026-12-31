import XuGap.LocalTransport

/-!
# Translations on the local algebras

Conjugate the commutant back to the original region. This needs
the full closed graphs because a commutant operator is not required
to preserve the smooth domain.
-/

noncomputable section

open Set ContinuousLinearMap

open scoped InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {U V : H →L[ℂ] H}

variable [CompleteSpace H] {S : JointSpectrum H} {ι L : Type*}
  [Group L] [TopologicalSpace L] (X : ContinuumSector S L ι)
  {O : Set Momentum}

theorem JointSpectrum.transport_adjoint (S : JointSpectrum H) (x : Momentum) (U : H →L[ℂ] H) :
    adjoint (S.transport x U) = S.transport x (adjoint U) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [adjoint_inner_right]
  change ⟪S.move x (U (S.move (-x) u)),v⟫_ℂ =
    ⟪u,S.move x (adjoint U (S.move (-x) v))⟫_ℂ
  rw [S.move_inner,← adjoint_inner_right, S.move_inner,neg_neg]

end XuGap
