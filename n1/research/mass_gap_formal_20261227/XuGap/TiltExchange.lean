import XuGap.ShortPull

/-!
# Graded exchange after transporting a pair of local polynomials
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Classical
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : JointSpectrum H} {e : GapScale} {b c d : ℝ}
  {u v : H} {D Y : ℝ → H →L[ℂ] H}
variable {L : Type} [Group L] [TopologicalSpace L] {A : LorentzAction S L} {g : L} {z : ℂ}
variable {U V : CoreField S.resolution.smooth} {p q : Bool}

theorem conjugate_transport {M : Type} [AddCommGroup M] [Module ℂ M]
    (T L R : M ≃ₗ[ℂ] M) (h : ∀ x, L (T x) = T (R x)) (a : Module.End ℂ M) :
    L.conj (T.conj a) = T.conj (R.conj a) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := L.surjective x
  obtain ⟨z,rfl⟩ := T.surjective y
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,h,h,
    LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]

theorem LorentzAction.tilt_shift (A : LorentzAction S L) (g : L) (e : GapScale)
    (U : CoreField S.resolution.smooth) (t : ℝ) :
    (((A.symmetry g).map U).atTime e t).act =
      (A.symmetry g).V.conj ((S.shiftSymmetry (A.tilt g e t)).V.conj U.act) := by
  apply conjugate_transport (A.symmetry g).V (S.shiftSymmetry (scaledPosition e t 0)).V
  intro x
  apply Subtype.ext
  change S.move (scaledPosition e t 0) ((A.motion g).W x) =
    (A.motion g).W (S.move (A.tilt g e t) x)
  rw [← A.move,tilt,LinearEquiv.apply_symm_apply]

theorem CoreSymmetry.exchange {D : Submodule ℂ H} (T : CoreSymmetry D)
    {a b : Module.End ℂ D} (h : fieldExchange p q a b) :
    fieldExchange p q (T.V.conj a) (T.V.conj b) := by
  unfold fieldExchange at *
  rw [← T.multiply,← T.multiply,h]
  split <;> simp

#print axioms XuGap.conjugate_transport
#print axioms XuGap.LorentzAction.tilt_shift
#print axioms XuGap.CoreSymmetry.exchange

end XuGap
