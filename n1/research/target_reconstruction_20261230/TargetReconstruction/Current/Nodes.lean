import TargetReconstruction.Statements.CurrentInputs
import TargetReconstruction.Cone.Nodes

/-!
# The stress tensor from the supercurrent: a split of `StressFromCurrent`

The Ward identities of `δ` and `δ*` beside all words are taken from `ConeFromFlux`. The nodes use the right angles only; none of `Reconstruction`, `ChargeExtension`, `SectorWard`, `WardFromFlux` and `UpperVacuum` occurs.

This file has definitions only.
-/

namespace TargetReconstruction.Current
open Matrix Complex MeasureTheory Filter Paper Cone
open scoped Topology
noncomputable section

/-- `D` is the flux of `J`: the clause `Flows.flux`. -/
def IsFlux {V : Type} [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (J : Fin 4 → V) (D : V →ₗ[ℂ] V) : Prop :=
  ∀ k (u : Fin k → V) x, Function.Injective x → ∀ i, Tendsto (fun r => boxFlux G J (x i) r x u) (𝓝[>] 0) (𝓝 (G k x fun n => if n < i then o.par (u n) else if n = i then D (u n) else u n))

/-- **C1.** The flux of the adjoint current is the adjoint variation. The sign: the reflection of the time changes the sign of the outer normal for the time, and the complex conjugation that of the weights in space. -/
def StarFlowsNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V) (J : Fin 4 → V) (D : V →ₗ[ℂ] V),
    RightAngles o G → Derives G d → Flows o G d J D → IsFlux o G (fun μ => o.star (J μ)) (o.adjointVariation D)

/-- **C2.** The flux of the varied current `D' J` is the sum of the two variations, in both orders. Only the Ward identity of `D'` is used, twice, and the flux of `J`. -/
def TwiceNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V) (J : Fin 4 → V) (D D' : V →ₗ[ℂ] V),
    RightAngles o G → (∀ μ, IsNull G (o.par (J μ) + J μ)) → IsFlux o G J D → VarLaws o G d D' → (∀ w, Apart w → wardSum o G D' w = 0) →
      ∀ k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
        Tendsto (fun r => boxFlux G (fun μ => D' (J μ)) (x i) r x u) (𝓝[>] 0) (𝓝 (G k x (Function.update u i (D (D' (u i)) + D' (D (u i))))))

/-- **C3.** The variation of the supercurrent is a tensor under the right angles. -/
def TensorNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (o' : Ops (Field → ℂ)) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ) (G : Points V),
    RightAngles o G → TargetLabels o o' j → Derives G d → (∀ α, Flows o G d (currentOf j z y · α) (δ α)) →
      ∀ A B R, RightAngle A B → Turns A B R → ∀ μ ν,
        IsNull G (o.rot (A,B) (variationTensor o j δ z y μ ν) - ∑ κ, ∑ l, ((R κ μ * R l ν : ℝ) : ℂ) • variationTensor o j δ z y κ l)

/-- **C4.** The derivatives commute. -/
def CommuteNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V), RightAngles o G → Derives G d → ∀ μ ν v, IsNull G (d μ (d ν v) - d ν (d μ v))

/-- **C5.** A curl has no flux through a small box around a field, which may be singular there (Stokes: the edges of the faces cancel). -/
def CurlNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V), RightAngles o G → Derives G d →
    ∀ (A : Fin 4 → Fin 4 → V), (∀ μ ρ, A μ ρ = -A ρ μ) → ∀ k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
      Tendsto (fun r => fluxOut (fun μ p => G (k+1) (Fin.cons p x) (Fin.cons (∑ ρ, d ρ (A μ ρ)) u)) (x i) r) (𝓝[>] 0) (𝓝 0)

/-- **C6.** The adjoint of the variation of the supercurrent: the two halves are exchanged. -/
def AdjointNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ) (G : Points V),
    RightAngles o G → (∀ α, VarLaws o G d (δ α)) → (∀ μ α, o.par (currentOf j z y μ α) = -currentOf j z y μ α) →
      ∀ μ ν, IsNull G (o.star (variationTensor o j δ z y μ ν) - ((if μ = 3 then -1 else 1) * (if ν = 3 then -1 else 1) : ℂ) • variationTensor o j δ z y μ ν)

end
end TargetReconstruction.Current
