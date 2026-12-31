import ChargeLimit.PartVector
import ChargeLimit.SectorEquations
import ChargeLimit.TubeSection
import ChargeLimit.Unseparated

/-! Resolution of an aggregate realization, with literal article
fields, vacuum domains, continued functions and Schwinger tests.
The sector identities have simultaneous quantifiers. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Physical
open GNS Ordered
variable {T R : QuantumTheory} {S : Type} [MeasurableSpace S] {P : Measure S}

lemma whole (W : IsWightman R) : Unseparated R :=
  ⟨base W,W.vacuum_unit,W.spectrum,W.antisymmetric,W.analytic,W.boundary⟩

structure SectorModel (m : Word → ℂ) (R : QuantumTheory) : Prop where
  valid : IsWightman R
  core : WordDomain valid
  value : vacuumNumber (kin valid) = m

namespace SectorModel
variable {m : Word → ℂ}

theorem exists_of (h : MomentAxioms m) : ∃ R, SectorModel m R := by
  obtain ⟨g,he⟩ := h.reconstruct
  let W := g.wightman g.energy
  exact ⟨g.model,W,g.words,(g.number (kin W)).trans he⟩

theorem analytic (h : SectorModel m R) {k : ℕ} (l : Fin k → Paper.Field)
    {z : ComplexPoints k} (hz : z ∈ tube k) :
    R.continued l z = Tubes.analyticValue m l z := by
  rw [← h.value]
  exact (whole h.valid).tube_eq l hz

theorem euclidean (h : SectorModel m R) (k : ℕ) :
    Agrees (sector R) (Tubes.euclidean m) k := by
  rw [← h.value]
  exact (whole h.valid).agrees k

end SectorModel

structure OperatorLaw (H : Unseparated T) (P : Measure S) (R : S → QuantumTheory) : Prop where
  probability : IsProbabilityMeasure P
  valid : ∀ s, IsWightman (R s)
  core : ∀ s, WordDomain (valid s)
  equations : ∀ s, Vacua.Preserves T (R s)
  words : WordMean P (fun s => vacuumNumber (kin (valid s))) H.number
  part : ∀ A : Set S, ∃ y : T.domain, (∀ a, T.poincare a 1 y = y) ∧
    (A = Set.univ → (y:T.H) = T.vacuum) ∧ ∀ w : Word,
      (∫ s in A, vacuumNumber (kin (valid s)) w ∂P) = ⟪(y:T.H),(vec H.V w:T.H)⟫_ℂ
  analytic : ∀ {k : ℕ} (l : Fin k → Paper.Field) (z : ComplexPoints k), z ∈ tube k →
    MeanValue P (fun s => (R s).continued l z) (T.continued l z)
  bounded : ∀ {k : ℕ} (l : Fin k → Paper.Field) (K : Set (ComplexPoints k)),
    IsCompact K → K ⊆ tube k → ∃ C : ℝ, ∀ s, ∀ z ∈ K, ‖(R s).continued l z‖ ≤ C
  ordered : ∀ {k : ℕ} (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)), TimeOrdered f →
    MeanValue P (fun s => (R s).schwinger l f) (T.schwinger l f)

namespace Unseparated
variable (H : Unseparated T) {M : S → Word → ℂ}

lemma part [IsProbabilityMeasure P] (hd : Vacua.Fixed H.W ≤ T.domain)
    (hm : WordMean P M H.number) (hs : ∀ s, MomentAxioms (M s)) (A : Set S) :
    ∃ y : T.domain, (∀ a, T.poincare a 1 y = y) ∧
    (A = Set.univ → (y:T.H) = T.vacuum) ∧ ∀ w : Word,
      (∫ s in A, M s w ∂P) = ⟪(y:T.H),(vec H.V w:T.H)⟫_ℂ := by
  obtain ⟨y,hy,he⟩ := hm.part_vector H.W (Eventually.of_forall fun s =>
    (hs s).core.state) A
  refine ⟨⟨y,hd y.property⟩,y.property,hy,fun w => ?_⟩
  simpa only [read_ket,Realization.evaluation_ket] using he (ket w)

theorem assemble [IsProbabilityMeasure P] (hd : Vacua.Fixed H.W ≤ T.domain)
    (hm : WordMean P M H.number) (hs : ∀ s, MomentAxioms (M s))
    {A : S → QuantumTheory} (ha : ∀ s, SectorModel (M s) (A s))
    (he : ∀ s, Vacua.Preserves T (A s))
    (hb : ∀ {k : ℕ} (l : Fin k → Paper.Field) (K : Set (ComplexPoints k)),
      IsCompact K → K ⊆ tube k → ∃ C : ℝ, ∀ s, ∀ z ∈ K, ‖(A s).continued l z‖ ≤ C) :
    OperatorLaw H P A := by
  have hp : ∀ᵐ s ∂P, SpectralMoments (M s) :=
    Eventually.of_forall fun s => (hs s).toSpectralMoments
  have hv (s : S) : vacuumNumber (kin (ha s).valid) = M s := (ha s).value
  refine ⟨inferInstance,fun s => (ha s).valid,fun s => (ha s).core,he,?_,?_,?_,hb,?_⟩
  · simp only [hv]
    exact hm
  · simp only [hv]
    exact H.part hd hm hs
  · intro k l z hz
    exact (hm.analytic hp l hz).congr (Eventually.of_forall fun s =>
      ((ha s).analytic l hz).symm) (H.tube_eq l hz).symm
  · intro k l f hf
    exact (hm.euclidean l hp hf).congr (Eventually.of_forall fun s =>
      ((ha s).euclidean k l f hf).symm) (H.agrees k l f hf).symm

end Unseparated
end ChargeLimit.Physical
