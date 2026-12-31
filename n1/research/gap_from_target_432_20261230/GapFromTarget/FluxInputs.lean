import GapFromTarget.Inputs
import TargetReconstruction.Statements.FluxInputs

/-!
# The inputs for the mass gap with the flux in place of the charges: statements

`GapInputs` asks for the charges in almost every sector (`charges`, `charge`; Step 28). `GapFluxInputs` contains `TargetReconstruction.FluxInputs` instead: the variation of a label is the flux of the current around this field, and the vacuum
energy density is zero (`FluxLaws`). The variation of the adjoint charge is no datum any more; it is `o.adjointVariation (δ α)`. All other clauses are those of `GapInputs`, with the same text.

`GapFromFlux` says that the clause `charge` then holds. So `GapFluxInputs.toGap` gives `GapInputs` with the same data. This file has no theorem about the charges; the proof is in `GapFromTarget.Flux`.
-/

noncomputable section
open Complex MeasureTheory Filter GoT GoT.Theory LatticeGap LatticeDag.Action
open Paper (Space Field QuantumTheory IsChargeSequence lorentzForm)
open TargetReconstruction (Ops Points IsNull Wightman Regular Continues Decomposes Charges unit current)
open scoped Topology InnerProductSpace SchwartzMap

namespace GapFromTarget

/-- **All inputs, with the flux.** `V` are the labels of all local fields of the notes, without the identity. The clauses after `named` are explained at `GapInputs`; each of them is *open*. -/
structure GapFluxInputs extends TargetReconstruction.FluxInputs where
  names : Names V
  graded : Graded o j d δ (fun α => o.adjointVariation (δ α)) names
  named : Named o G j names z y
  half : InSectors o G fun F => ∀ K, Nonempty (Frame o j d δ (fun α => o.adjointVariation (δ α)) names F K) → HalfT K
  trace_ne : InSectors o G fun F => ∀ K, Nonempty (Frame o j d δ (fun α => o.adjointVariation (δ α)) names F K) → ∑ μ, K.Θ μ μ ≠ 0
  curl : InSectors o G fun F => ∀ K, Nonempty (Frame o j d δ (fun α => o.adjointVariation (δ α)) names F K) → CurrentCurl K
  rotation_trivial : InSectors o G fun F => ∀ K, Nonempty (Frame o j d δ (fun α => o.adjointVariation (δ α)) names F K) → RotationTrivial K
  expansion : InSectors o G fun F => ∀ K, Nonempty (Frame o j d δ (fun α => o.adjointVariation (δ α)) names F K) → Nonempty (K.ShortDistance 10 10)
  ring : InSectors o G fun F => ∀ K, Nonempty (Frame o j d δ (fun α => o.adjointVariation (δ α)) names F K) → ∃ S : K.ShortDistance 6 6, K.RingRelation S
  condensate : InSectors o G fun F => ∀ K, Nonempty (Frame o j d δ (fun α => o.adjointVariation (δ α)) names F K) → Condensate K

attribute [local instance] TargetReconstruction.FluxInputs.group TargetReconstruction.FluxInputs.module

/-- The clause `charge` of `GapInputs`, for the data of `X`. -/
def GapFluxInputs.Charge (X : GapFluxInputs) : Prop :=
  InSectors X.o X.G fun F => ∃ Q Qstar, Charges X.o F X.j X.δ (fun α => X.o.adjointVariation (X.δ α)) X.z X.y Q Qstar ∧
    ∀ α h, IsChargeSequence h → ∀ ψ ∈ F.words Set.univ, ∀ χ ∈ F.words Set.univ,
      Tendsto (fun R => ⟪(ψ : F.H), F.field (X.j (current X.z X.y 3 (Fin.castAdd 2 α))) (h R) χ⟫_ℂ) atTop (𝓝 ⟪(ψ : F.H), Q α χ⟫_ℂ)

/-- `GapInputs` with the same data. -/
def GapFluxInputs.toGap (X : GapFluxInputs) (h : X.Charge) : GapInputs where
  V := X.V
  o := X.o
  o' := X.o'
  j := X.j
  d := X.d
  δ := X.δ
  δstar := fun α => X.o.adjointVariation (X.δ α)
  z := X.z
  y := X.y
  w := X.w
  G := X.G
  c := X.c
  N := X.N
  a := X.a
  β := X.β
  Z := X.Z
  countable := X.countable
  limit := X.limit
  euclidean := X.euclidean
  labels := X.labels
  laws := X.laws
  charges := fun T hT hr hc hn S _ P F hd => (h T hT hr hc hn S P F hd).mono fun _ ⟨Q, Qstar, h, _⟩ => ⟨Q, Qstar, h⟩
  interaction := X.interaction
  names := X.names
  graded := X.graded
  named := X.named
  charge := h
  half := X.half
  trace_ne := X.trace_ne
  curl := X.curl
  rotation_trivial := X.rotation_trivial
  expansion := X.expansion
  ring := X.ring
  condensate := X.condensate

/-- **With the flux, the charges need no input of their own.** -/
def GapFromFlux : Prop := ∀ X : GapFluxInputs, X.Charge

end GapFromTarget
