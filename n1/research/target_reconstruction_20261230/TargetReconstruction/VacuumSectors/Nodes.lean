import TargetReconstruction.Statements.Sectors
import TargetReconstruction.Reconstruction.Nodes
import LatticeDag.SectorNodes

/-! # `Sectors` from the theorems about central measures: statements

The donors (`CentralMeasure`, `SectorFibres`, `LorentzFixed`, `SectorVacuum`) take a theory of type `GoT.Theory` and give a measure space `Λ` with
a theory for each point. This file has the closed statements that lead from `Wightman` and `Regular` to the donors and back.
Nothing is proved about them here. -/

namespace TargetReconstruction.Donor
open MeasureTheory Filter Complex Matrix Paper GoT LatticeGap LatticeDag.Sectors
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- `plain` with an increasing family of label spaces. -/
@[reducible] def leveled {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (o : TargetReconstruction.Ops V)
    (d : ℕ → Submodule ℂ V) (U : PoincareRep H) (Ω : U.smooth) (φ : V →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ U.smooth) : GoT.Theory :=
  { plain o U Ω φ with dim := d }

/-- **A.** Each theory with `Wightman` and `Regular` comes from a theory of the donors. -/
def FromWightman : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : TargetReconstruction.Ops V) (T : TargetReconstruction.Theory V), Wightman o T → Regular T →
    ∃ (U : PoincareRep T.H) (Ω : U.smooth) (φ : V →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ U.smooth)
      (W : ∀ k : ℕ, (Fin k → V) → (Fin k → Fin 4 → ℂ) → ℂ), Old o U Ω φ W ∧ T = new U Ω φ W

/-- **B.** Countably many labels span: there are finite dimensional label spaces, invariant under rotations, that contain all labels. -/
def Levels : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : TargetReconstruction.Ops V), (∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤) →
    ∃ d : ℕ → Submodule ℂ V, (∀ n, FiniteDimensional ℂ (d n)) ∧ (∀ v, ∃ n, v ∈ d n) ∧ ∀ g n, ∀ v ∈ d n, o.rot g v ∈ d n

/-- What holds in almost every sector. -/
structure OnePure (T : GoT.Theory) : Prop where
  fields : Fields T
  relativity : Relativity T
  locality : Locality T
  unique : VacuumUnique T

/-- **C.** The donors together: the central measure and the sectors. -/
def AlmostPure : Prop :=
  ∀ T : GoT.Theory, LabelSpaces T → LabelRotations T → Fields T → Locality T → Relativity T →
    ∃ (C : Central T) (F : C.Λ → Sector T), FibreLaws C F ∧ ∀ᵐ a ∂C.μ, OnePure (F a).theory

/-- One family of Schwartz functions `R z` gives the function in the tube of each theory. -/
structure IsTubeKernel (k : ℕ) (R : (Fin k → Fin 4 → ℂ) → 𝓢(Fin k → E4, ℂ)) : Prop where
  continuousOn : ContinuousOn R (LatticeGap.tube k)
  continues : ∀ T : GoT.Theory, Fields T → T.U.SpectrumIn GoT.forwardCone → ∀ (v : Fin k → T.L) (Φ : 𝓢(Fin k → E4, ℂ) →L[ℂ] T.H),
    IsSmearing T v Φ → LatticeGap.Continues T v fun z => ⟪(T.Ω : T.H), Φ (R z)⟫_ℂ

/-- **D1.** -/
def TubeKernel : Prop := ∀ k, ∃ R, IsTubeKernel k R

/-- Outside one null set the products of fields in the sectors are maps `Φ` of test functions of all points, with bounds that do not depend
on the sector, and their vacuum values average over each set of sectors. -/
structure GoodSectors {T : GoT.Theory} (C : Central T) (F : C.Λ → Sector T) (good : Set C.Λ)
    (Φ : ∀ (a : C.Λ) (k : ℕ), (Fin k → T.L) → 𝓢(Fin k → E4, ℂ) →L[ℂ] (F a).H) : Prop where
  meas : MeasurableSet good
  null : C.μ goodᶜ = 0
  pure : ∀ a ∈ good, OnePure (F a).theory
  smearing : ∀ a ∈ good, ∀ k (v : Fin k → T.L), IsSmearing (F a).theory v (Φ a k v)
  bound : ∀ k (v : Fin k → T.L), ∃ (c : ℝ) (s : Finset (ℕ × ℕ)), ∀ a ∈ good, ∀ P,
    ‖Φ a k v P‖ ≤ c * s.sup (schwartzSeminormFamily ℂ (Fin k → E4) ℂ) P
  value : ∀ k (v : Fin k → T.L) (Φ' : 𝓢(Fin k → E4, ℂ) →L[ℂ] T.H), IsSmearing T v Φ' → ∀ P,
    Integrable (fun a => ⟪((F a).Ω : (F a).H), Φ a k v P⟫_ℂ) C.μ ∧ ∀ E, MeasurableSet E →
      ∫ a in E, ⟪((F a).Ω : (F a).H), Φ a k v P⟫_ℂ ∂C.μ = ⟪(T.Ω : T.H), C.R E (Φ' P)⟫_ℂ

/-- **D2.** -/
def UniformSmearing : Prop :=
  ∀ T : GoT.Theory, LabelSpaces T → Fields T → T.U.SpectrumIn GoT.forwardCone → ∀ (C : Central T) (F : C.Λ → Sector T), FibreLaws C F →
    (∀ᵐ a ∂C.μ, OnePure (F a).theory) → ∃ good Φ, GoodSectors C F good Φ

/-- **E1.** The integral over Euclidean points and the average over the sectors can be exchanged. A statement about functions only. -/
def SmearedAverage : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P] (k : ℕ) (F : S → (Fin k → Fin 4 → ℂ) → ℂ) (G : (Fin k → Fin 4 → ℂ) → ℂ),
    (∀ s, ContinuousOn (F s) (Paper.tube k)) → (∀ z ∈ Paper.tube k, Integrable (fun s => F s z) P ∧ ∫ s, F s z ∂P = G z) →
    (∀ K : Set (Fin k → Fin 4 → ℂ), IsCompact K → K ⊆ Paper.tube k → ∃ C : ℝ, ∀ s, ∀ z ∈ K, ‖F s z‖ ≤ C) →
    ∀ f : 𝓢(Fin k → Space, ℂ), Paper.TimeOrdered f →
      Integrable (fun s => ∫ y, f y * F s (euclidean y)) P ∧ ∫ s, (∫ y, f y * F s (euclidean y)) ∂P = ∫ y, f y * G (euclidean y)

/-- The theory at the point `a`, in the types of `Paper.Target`, with labels in `V`. -/
def sectorTheory {T : GoT.Theory} {C : Central T} (F : C.Λ → Sector T) (Φ : ∀ (a : C.Λ) (k : ℕ), (Fin k → T.L) → 𝓢(Fin k → E4, ℂ) →L[ℂ] (F a).H)
    (R : ∀ k, (Fin k → Fin 4 → ℂ) → 𝓢(Fin k → E4, ℂ)) (a : C.Λ) : TargetReconstruction.Theory T.L :=
  new (F a).U (F a).Ω (F a).field fun k v z => ⟪((F a).Ω : (F a).H), Φ a k v (R k z)⟫_ℂ

/-- **E2.** The clauses `average`, `bounded` and `part` of `Decomposes` for the sectors in `good`, in the coordinates of `Paper.Target`. -/
def SectorCoordinates : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : TargetReconstruction.Ops V) (d : ℕ → Submodule ℂ V) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H) (Ω : U.smooth) (φ : V →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ U.smooth)
    (W : ∀ k : ℕ, (Fin k → V) → (Fin k → Fin 4 → ℂ) → ℂ), Old o U Ω φ W →
    ∀ R : ∀ k, (Fin k → Fin 4 → ℂ) → 𝓢(Fin k → E4, ℂ), (∀ k, IsTubeKernel k (R k)) →
    ∀ (C : Central (leveled o d U Ω φ)) (F : C.Λ → Sector (leveled o d U Ω φ)) (good : Set C.Λ)
      (Φ : ∀ (a : C.Λ) (k : ℕ), (Fin k → V) → 𝓢(Fin k → E4, ℂ) →L[ℂ] (F a).H), GoodSectors C F good Φ →
      (∀ {k : ℕ} (v : Fin k → V), ∀ z ∈ Paper.tube k, Integrable (fun a => (sectorTheory F Φ R a).continued v z) C.μ ∧
        ∫ a, (sectorTheory F Φ R a).continued v z ∂C.μ = (new U Ω φ W).continued v z) ∧
      (∀ {k : ℕ} (v : Fin k → V) (K : Set (Fin k → Fin 4 → ℂ)), IsCompact K → K ⊆ Paper.tube k → ∃ c : ℝ, ∀ a ∈ good, ∀ z ∈ K,
        ‖(sectorTheory F Φ R a).continued v z‖ ≤ c) ∧
      ∀ E, MeasurableSet E → ∃ Ω' : (new U Ω φ W).domain, (∀ a, (new U Ω φ W).poincare a 1 Ω' = Ω') ∧ (E = Set.univ → (Ω' : (new U Ω φ W).H) = (new U Ω φ W).vacuum) ∧
        ∀ w : List (V × TargetReconstruction.Test),
          Integrable (fun a => ⟪(sectorTheory F Φ R a).vacuum, (sectorTheory F Φ R a).word w ⟨(sectorTheory F Φ R a).vacuum, (F a).Ω.2⟩⟫_ℂ) C.μ ∧
          ∫ a in E, ⟪(sectorTheory F Φ R a).vacuum, (sectorTheory F Φ R a).word w ⟨(sectorTheory F Φ R a).vacuum, (F a).Ω.2⟩⟫_ℂ ∂C.μ =
            ⟪(Ω' : (new U Ω φ W).H), (new U Ω φ W).word w ⟨(new U Ω φ W).vacuum, Ω.2⟩⟫_ℂ

end
end TargetReconstruction.Donor
