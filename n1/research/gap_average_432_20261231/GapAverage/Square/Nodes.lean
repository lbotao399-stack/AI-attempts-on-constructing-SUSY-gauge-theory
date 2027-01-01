import GapAverage.Nodes
import GapAverage.AllAverage

/-!
# The last four clauses: statements of the steps

`RingAt S ξ` is the ring relation for the expansion `S` with the number `ξ`. Definitions only.
-/

noncomputable section
open Complex GoT GoT.Theory LatticeGap LatticeDag.Action
open Paper (Space Field)
open TargetReconstruction (Ops Wightman Regular unit)
open GapFromTarget (Names Frame CurrentCurl)
open scoped InnerProductSpace

namespace GapAverage

/-- Statements about labels alone pass between two theories with the same zero fields. -/
def LabelsNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) (N : Names V)
    (T F : TargetReconstruction.Theory V) (K K' : GoT.Theory), Nonempty (Frame o j d δ δstar N T K) → Nonempty (Frame o j d δ δstar N F K') →
    (∀ v, Zero F v ↔ Zero T v) → (CurrentCurl K → CurrentCurl K') ∧ (RotationTrivial K → RotationTrivial K')

/-- The ring relation passes to another frame of the same theory, with the same number. -/
def RingNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) (N : Names V)
    (F : TargetReconstruction.Theory V) (K K' : GoT.Theory), Wightman o F → Regular F → Nonempty (Frame o j d δ δstar N F K) → Nonempty (Frame o j d δ δstar N F K') →
    ∀ (S : K.ShortDistance 6 6) (ξ : ℂ), RingAt K S ξ → ∃ S' : K'.ShortDistance 6 6, RingAt K' S' ξ

/-- **The value of the bilinear in one vacuum.** Its square is the number of the ring relation, and the two-point function is this square. -/
def ValueNode : Prop :=
  ∀ T : GoT.Theory, GapFromTarget.Target T → GapFromTarget.Steps T → HalfT T → ∀ (S : T.ShortDistance 6 6) (ξ : ℂ), RingAt T S ξ →
    ∃ v : ℂ, v ^ 2 = ξ ∧ (∀ h : GoT.Test, ⟪(T.Ω : T.H), (T.field T.φ h T.Ω : T.H)⟫_ℂ = v * ∫ x, h x) ∧
      ∀ f g : GoT.Test, ⟪(T.Ω : T.H), (T.field T.φ f (T.field T.φ g T.Ω) : T.H)⟫_ℂ = v ^ 2 * (∫ x, f x) * ∫ x, g x

/-- The value of the bilinear does not depend on the frame. -/
def CondensateNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) (N : Names V)
    (F : TargetReconstruction.Theory V) (K K' : GoT.Theory), Wightman o F → Regular F → Nonempty (Frame o j d δ δstar N F K) → Nonempty (Frame o j d δ δstar N F K') →
    Condensate K → Condensate K'

/-- If the two-point function of the bilinear vanishes in real time, then its continuation is zero. -/
def PairNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) (N : Names V)
    (F : TargetReconstruction.Theory V) (K : GoT.Theory), Wightman o F → Regular F → Nonempty (Frame o j d δ δstar N F K) →
    (∀ f g : GoT.Test, ⟪(K.Ω : K.H), (K.field K.φ f (K.field K.φ g K.Ω) : K.H)⟫_ℂ = 0) →
    ∀ z ∈ Paper.tube 2, F.continued (fun _ : Fin 2 => j (unit (.bilinear true))) z = 0

end GapAverage
