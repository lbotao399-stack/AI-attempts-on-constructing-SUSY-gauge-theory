import GapAverage.Port.SectorStatements
import GapAverage.Statements

/-!
# The steps from the average to the sectors: statements

`T` is the theory of the average and `F s` are its vacuum sectors. `K` is a theory in the frame of the gap theorem (`GapFromTarget.Frame`). Definitions only.
-/

noncomputable section
open Complex MeasureTheory Filter GoT GoT.Theory LatticeGap LatticeDag.Action
open Paper (Space Field IsChargeSequence)
open TargetReconstruction (Ops Points IsNull Wightman Regular Continues Decomposes Charges unit current AverageInputs)
open GapFromTarget (Names Frame Graded)
open GapAverage.Port (OperatorLaws)
open scoped Topology InnerProductSpace SchwartzMap

namespace GapAverage

/-- The field of `v` is zero in `F`. -/
def Zero {V : Type} [AddCommGroup V] [Module ℂ V] (F : TargetReconstruction.Theory V) (v : V) : Prop := ∀ f, F.field v f = 0

/-- **A label with the field zero in a sector is null for the average.** Two-point functions that settle converge in almost every sector, and the rank cannot go up in the limit. -/
def RankNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (T : TargetReconstruction.Theory V) (hT : Wightman o T), Regular T → Continues T G →
    (∀ v, IsNull G v → Zero T v) → (∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤) →
    ∀ (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → TargetReconstruction.Theory V), Decomposes o T hT P F →
      ∀ D : Submodule ℂ V, FiniteDimensional ℂ D → FullRank o G D → ∀ᵐ s ∂P, ∀ v ∈ D, Zero (F s) v → IsNull G v

/-- **A theory of the target in the frame of the gap theorem.** Neither charges nor one vacuum are needed, only that the variations of labels respect zero fields. -/
def FrameNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) (N : Names V)
    (F : TargetReconstruction.Theory V), Wightman o F → Regular F →
    (∀ μ v, Zero F v → Zero F (d μ v)) → (∀ α v, Zero F v → Zero F (δ α v)) → (∀ α v, Zero F v → Zero F (δstar α v)) →
    ∃ K, Nonempty (Frame o j d δ δstar N F K)

/-- The clauses about operators and labels, in each frame. -/
def LawsNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) (N : Names V)
    (F : TargetReconstruction.Theory V) (K : GoT.Theory), Wightman o F → Regular F → Graded o j d δ δstar N → Nonempty (Frame o j d δ δstar N F K) →
    LabelSpaces K ∧ LabelRotations K ∧ OperatorLaws K

/-- **The sectors with the labels of the average.** If almost every sector has the zero fields of the average, the sectors can be written with the labels of `K`. -/
def MixtureNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) (N : Names V)
    (T : TargetReconstruction.Theory V) (hT : Wightman o T), Regular T → ∀ K : GoT.Theory, Nonempty (Frame o j d δ δstar N T K) →
    ∀ (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → TargetReconstruction.Theory V), Decomposes o T hT P F →
      (∀ᵐ s ∂P, ∀ v, Zero (F s) v ↔ Zero T v) →
      ∃ E : S → LatticeGap.Sector K,
        (∀ l : List (K.L × Test), (∀ q ∈ l, HasCompactSupport q.2) → Integrable (fun s => vev (E s).theory l) P ∧ ∫ s, vev (E s).theory l ∂P = vev K l) ∧
        ∀ᵐ s ∂P, Nonempty (Frame o j d δ δstar N (F s) (E s).theory)

/-- Two frames of the same theory have the same expansions. -/
def ExpansionNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) (N : Names V)
    (F : TargetReconstruction.Theory V) (K K' : GoT.Theory), Wightman o F → Regular F → Nonempty (Frame o j d δ δstar N F K) → Nonempty (Frame o j d δ δstar N F K') →
    ∀ n m, Nonempty (K.ShortDistance n m) → Nonempty (K'.ShortDistance n m)

/-- The equations of the multiplet pass to a theory with more zero fields. -/
def HalfNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) (N : Names V)
    (T F : TargetReconstruction.Theory V) (K K' : GoT.Theory), Nonempty (Frame o j d δ δstar N T K) → Nonempty (Frame o j d δ δstar N F K') →
    (∀ v, Zero T v → Zero F v) → HalfT K → HalfT K'

/-- The charges with the limits beside words in all labels, for the data of `AverageInputs`. -/
def ChargeNode : Prop :=
  ∀ (X : AverageInputs) (T : TargetReconstruction.Theory X.V) (hT : Wightman X.o T), Regular T → Continues T X.G → (∀ v, IsNull X.G v → ∀ f, T.field v f = 0) →
    ∀ (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → TargetReconstruction.Theory X.V), Decomposes X.o T hT P F →
      ∀ᵐ s ∂P, ∃ Q Qstar : Fin 2 → (F s).domain →ₗ[ℂ] (F s).H, Charges X.o (F s) X.j X.δ (fun α => X.o.adjointVariation (X.δ α)) X.z X.y Q Qstar ∧
        ∀ α h, IsChargeSequence h → ∀ ψ ∈ (F s).words Set.univ, ∀ χ ∈ (F s).words Set.univ,
          Tendsto (fun R => ⟪(ψ : (F s).H), (F s).field (X.j (current X.z X.y 3 (Fin.castAdd 2 α))) (h R) χ⟫_ℂ) atTop (𝓝 ⟪(ψ : (F s).H), Q α χ⟫_ℂ)

end GapAverage
