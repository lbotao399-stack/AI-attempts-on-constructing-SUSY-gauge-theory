import XuGap.RotationModel

/-!
# Closed sets of rotation lifts and continuity at the pole
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap Pointwise
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E j : ℝ} {R : Spatial ≃ₗᵢ[ℝ] Spatial} {g : L}

def turnAfter (T : rotations) (a : ℝ × ℝ) : rotations :=
  asRotation ((capTurn a.1 a.2).symm.trans (rotationEquiv T)) (by
    rw [LinearIsometryEquiv.toLinearEquiv_trans,LinearEquiv.det_trans,rotationEquiv_det,
      capTurn_inv_det,one_mul])

theorem turnAfter_apply (T : rotations) (a : ℝ × ℝ) (x : Spatial) :
    (turnAfter T a).val x = T.val ((capTurn a.1 a.2).symm x) := rfl

theorem turnAfter_zero (T : rotations) : turnAfter T (0,0) = T := by
  apply Subtype.ext
  ext x : 1
  rw [turnAfter_apply,capTurn_inv_zero]

theorem spatial_operator_cont {Y : Type} [TopologicalSpace Y] {y : Y}
    {F : Y → Spatial →L[ℝ] Spatial} (h : ∀ p, ContinuousAt (fun z => F z p) y) :
    ContinuousAt F y := by
  let b := Module.finBasis ℝ Spatial
  let T := (LinearMap.toContinuousLinearMap :
    (Spatial →ₗ[ℝ] Spatial) ≃ₗ[ℝ] (Spatial →L[ℝ] Spatial)).toLinearMap.comp
    (b.constr ℝ (M' := Spatial)).toLinearMap
  have hc : ContinuousAt (fun z i => F z (b i)) y := continuousAt_pi.mpr (fun i => h _)
  have he : (fun z => T (fun i => F z (b i))) = F := by
    funext z
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    exact b.constr_basis ℝ _ i
  rw [← he]
  exact T.continuous_of_finiteDimensional.continuousAt.comp hc

theorem turnAfter_cont (T : rotations) : ContinuousAt (turnAfter T) (0,0) := by
  apply tendsto_subtype_rng.2
  exact spatial_operator_cont (F := fun a => (turnAfter T a).val)
    (fun p => T.val.continuous.continuousAt.comp (capTurn_inv_cont p))

def LorentzAction.rotationSet (A : LorentzAction S L) (K : Set L) : Set rotations :=
  {T | ∃ g ∈ K, A.momentum g = spatialTurn (rotationEquiv T)}

theorem LorentzAction.rotationSet_closed (A : LorentzAction S L)
    (hc : ∀ p, Continuous fun g => A.momentum g p) {K : Set L} (hk : IsCompact K) :
    IsClosed (A.rotationSet K) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let F : Set (K × rotations) := {z | ∀ p, A.momentum z.1 p = (p.1,z.2.val p.2)}
  have hF : IsClosed F := by
    unfold F
    rw [setOf_forall]
    apply isClosed_iInter
    intro p
    exact isClosed_eq ((hc p).comp (continuous_subtype_val.comp continuous_fst))
      (continuous_const.prodMk ((continuous_subtype_val.comp continuous_snd).clm_apply continuous_const))
  have he : A.rotationSet K = Prod.snd '' F := by
    ext T
    constructor
    · rintro ⟨g,hg,ha⟩
      exact ⟨(⟨g,hg⟩,T),fun p => congrFun ha p,rfl⟩
    rintro ⟨⟨g,T⟩,hz,rfl⟩
    exact ⟨g,g.property,funext hz⟩
  rw [he]
  exact isClosedMap_snd_of_compactSpace _ hF

#print axioms XuGap.turnAfter_apply
#print axioms XuGap.turnAfter_zero
#print axioms XuGap.spatial_operator_cont
#print axioms XuGap.turnAfter_cont
#print axioms XuGap.LorentzAction.rotationSet_closed

end XuGap
