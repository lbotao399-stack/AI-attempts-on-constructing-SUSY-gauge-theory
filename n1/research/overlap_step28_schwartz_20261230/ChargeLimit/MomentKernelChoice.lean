import ChargeLimit.MomentExtension

/-! The Euclidean observables are functions of the scalar Minkowski moments.
At each order only the values on compact product tests are used. The default
zero distribution is immaterial on the class in the reconstruction theorem. -/
noncomputable section
open Paper
open scoped SchwartzMap
namespace ChargeLimit.Tubes
open Physical Ordered GNS
variable {k : ℕ} {T : QuantumTheory}

def ReadsProducts (m : Word → ℂ) (l : Fin k → Paper.Field) (Φ : Functional k) : Prop :=
  ∀ (f : Fin k → Test) (P : 𝓢(Bundle k,ℂ)), (∀ j, HasCompactSupport (⇑(f j))) →
    (∀ x, P x = ∏ j, f j (x j)) → Φ P = m (tuple l f)

open Classical in
def distribution (m : Word → ℂ) (l : Fin k → Paper.Field) : Functional k :=
  if h : ∃ Φ, ReadsProducts m l Φ then h.choose else 0

def euclidean (m : Word → ℂ) : Data :=
  projected (fun _ l => continuation (frequency (distribution m l)))

theorem ReadsProducts.unique {m : Word → ℂ} {l : Fin k → Paper.Field} {Φ : Functional k}
    (h : ReadsProducts m l Φ) : distribution m l = Φ := by
  have he : ∃ Ψ, ReadsProducts m l Ψ := ⟨_,h⟩
  rw [distribution,dif_pos he]
  exact functional_ext fun f P hc hp => (he.choose_spec f P hc hp).trans (h f P hc hp).symm

theorem represents_distribution (W : SectorBase T) (l : Fin k → Paper.Field) :
    Represents W l (distribution (vacuumNumber (kinBase W)) l) := by
  obtain ⟨Φ,h⟩ := moment_kernel W l
  have hp : ReadsProducts (vacuumNumber (kinBase W)) l Φ := fun f P _ => h f P
  rwa [hp.unique]

theorem euclidean_regular (W : SectorBase T) (hs : SpectrumCondition T) :
    Regular (euclidean (vacuumNumber (kinBase W))) ∧
      (euclidean (vacuumNumber (kinBase W))).moment = vacuumNumber (kinBase W) :=
  projection_regular _ (fun _ l => ((represents_distribution W l).restricted hs).holomorphic)
    (fun _ l => (represents_distribution W l).boundary hs)

end ChargeLimit.Tubes
namespace ChargeLimit.GNS
open Physical Ordered Tubes

structure SpectralMoments (m : Word → ℂ) : Prop where
  fields : FieldNumbers m
  invariant : Invariant (entry m)
  energy : EnergyNumbers (entry m)

variable {m : Word → ℂ}

theorem SpectralMoments.table (p : SpectralMoments m) :
    Ordered.Regular (euclidean m) ∧ (euclidean m).moment = m := by
  let Z : Data := ⟨fun _ _ => 0⟩
  let R := hilbert p.fields.positive
  let W := R.prior p.invariant Z p.fields
  have hn : vacuumNumber (kinBase W) = m := funext fun w => R.moment p.invariant Z _ w
  have hs := Realization.spectrum W (R.canonical p.invariant Z p.fields) (hn.symm ▸ p.energy)
  simpa only [hn] using euclidean_regular W hs

end ChargeLimit.GNS
