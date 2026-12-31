import ChargeLimit.MomentKernelChoice

/-! A scalar Wightman reconstruction theorem in both directions for the
precise spin, Majorana and tube conventions of the target. -/
noncomputable section
open Paper
namespace ChargeLimit.GNS
open Physical Ordered Tubes

structure MomentAxioms (m : Word → ℂ) : Prop extends SpectralMoments m where
  ergodic : Ergodic (entry m)

variable {m : Word → ℂ} {D : Data}

theorem MomentAxioms.core (h : MomentAxioms m) : CoreNumbers m :=
  ⟨h.fields.unit,h.fields.positive,h.invariant,h.ergodic,
    h.fields.local_,h.fields.antisymmetric⟩

theorem MomentAxioms.reconstruct (h : MomentAxioms m) :
    WightmanData (euclidean m) ∧ (euclidean m).moment = m := by
  obtain ⟨hr,he⟩ := h.table
  exact ⟨⟨⟨hr,he.symm ▸ h.core⟩,he.symm ▸ h.energy⟩,he⟩

theorem moment_axioms (h : WightmanData D) : MomentAxioms D.moment :=
  ⟨⟨h.numbers.fields h.regular,h.numbers.invariant,h.energy⟩,h.numbers.ergodic⟩

theorem wightman_moments_iff (m : Word → ℂ) : MomentAxioms m ↔
    ∃ T : QuantumTheory, ∃ W : IsWightman T, vacuumNumber (kin W) = m := by
  constructor
  · intro p
    obtain ⟨h,he⟩ := p.reconstruct
    exact ⟨h.model,h.wightman h.energy,(h.number _).trans he⟩
  rintro ⟨T,W,rfl⟩
  have he : (sector T).moment = vacuumNumber (kin W) := funext (sector_moment W)
  rw [← he]
  exact moment_axioms (numbers_of_sector W (fun _ _ _ _ => rfl))

theorem euclidean_agrees (h : WightmanData D) : ∀ k, Agrees D (euclidean D.moment) k :=
  (agrees_iff h.regular (moment_axioms h).table.1).mpr (moment_axioms h).table.2.symm

end ChargeLimit.GNS
