import ExactContacts.Complement

/-! # Linear and conjugate-linear symmetries of the splitting -/

noncomputable section
open LatticeGap LatticeDag.Symmetry LatticeCharacter Recon.Quarter
open SectorGap.LocalOrder.Jets
namespace ExactContacts

variable {σ : ℂ →+* ℂ} [RingHomCompTriple σ σ (RingHom.id ℂ)]
  {L : Submodule ℂ Label} [FiniteDimensional ℂ L] {T : Label →ₛₗ[σ] Label}
  (m : ∀ V W, labelForm (T V) (T W) = σ (labelForm V W))
  (a : ∀ V ∈ L, T V ∈ L)

include m a

theorem preimage_label {W : Label} (w : W ∈ L) : ∃ V ∈ L, T V = W := by
  let S : L →ₛₗ[σ] L := (T.comp L.subtype).codRestrict L (fun V => a V V.property)
  let A : L →ₗ[ℂ] L := S.comp S
  have inj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro V h
    have u : T (T V.val) = 0 := congrArg Subtype.val (show A V = 0 from h)
    have t := m (T V.val) (T V.val)
    rw [u,map_zero,m] at t
    have c : σ (σ (labelForm V.val V.val)) = RingHom.id ℂ (labelForm V.val V.val) :=
      RingHomCompTriple.comp_apply
    exact Subtype.ext (label_definite (t.trans c).symm)
  obtain ⟨Y,e⟩ := (LinearMap.injective_iff_surjective.mp inj) ⟨W,w⟩
  exact ⟨T Y.val,a _ Y.property,congrArg Subtype.val e⟩

theorem proj_action (V : Label) : proj L (T V) = T (proj L V) := by
  refine part_unique L (a _ (part_in L V)) ?_
  intro W w
  obtain ⟨U,u,rfl⟩ := preimage_label m a w
  rw [m,m]
  exact congrArg σ (part_form L V u).symm

omit m a in
theorem label_reflection (i : Fin 4) (V W : Label) :
    labelForm (lrefl i V) (lrefl i W) = starRingEnd ℂ (labelForm V W) :=
  label_metric (stable_refl i) (section_lift.reflection i) V W

omit m a in
theorem label_phase (V W : Label) :
    labelForm (lQuarter V) (lQuarter W) = labelForm V W :=
  label_metric stable_chiral section_lift.phase V W

omit m a in
theorem label_plane_metric {ρ σ : Fin 4} (h : ρ ≠ σ) (V W : Label) :
    labelForm (lquarter ρ σ V) (lquarter ρ σ W) = labelForm V W :=
  label_metric (stable_quarter h) (section_quarter h) V W

end ExactContacts
