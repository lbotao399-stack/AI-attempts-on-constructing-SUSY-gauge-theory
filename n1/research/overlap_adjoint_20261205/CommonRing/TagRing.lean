import CommonRing.LabelPhase
import CommonRing.CommonWitness

/-! The scalar and unit are literal even labels. The primitive is a single common field evaluated at the odd label. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
variable {S : NeutralShell E Y} {ξ : ℂ}
attribute [local instance] CommonPairTable.ug CommonPairTable.um CommonPairTable.uf
variable {P : SeparatedVariation S ξ} (T : CommonPairTable P)
variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (Z : ContinuumSector J Λ (Bool × W))
    (K : ActualOperators8Labels Z.fields) (A : ActualFreeFZAnchors Z.fields)
    (R : OriginalRealCompactTest → Bool → W →ₗ[ℂ] Module.End ℂ J.resolution.smooth)
    (read : ∀ f p w, R f p w = (Z.fields.smear (p,w) f.val).act)
    (tag : ∀ i, Z.fields.parity i = i.1)
local notation "FT" => actualFaithfulPointMultiplet Z.fields K A
local notation "VT" => ActualFaithfulFieldSpace Z.fields K A
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (bar : Fin 2 → Module.End ℂ W)
    (hb : ∀ i p w, K.barLabel i (p,w) = (!p,bar i w))
local notation "label" => actualFaithfulLabel Z K A
local notation "evenSlot" => taggedSlot Z K A R read tag false
local notation "oddSlot" => taggedSlot Z K A R read tag true

structure OriginalScalarColumns (O : WilsonTable M (VT)) (i j : W) where
  send : E →ₗ[ℂ] W
  lift : Y →ₗ[ℂ] W
  change : ∀ y f, R f false (bar 1 (lift y)) = R f false (send (S.variation y))
  columns : MeasuredColumns T.a (fun k => T.op k T.mean)
    (sendWithUnit (label (false,j)) ((evenSlot).comp send)) O (label (false,i))

include read tag hb in
theorem tagged_relation {I : Type} (sep : Separated I (VT))
    (O : WilsonTable M (VT)) (i j : W)
    (src : OriginalScalarColumns T Z K A R read tag bar O i j) (c : FinitePart) :
    O.collision c (label (false,i)) - ξ • (label (false,j)) =
      (FT).rightHook.q (spinUnit 1) (descentPhase⁻¹ • oddSlot (src.lift (T.witness c))) := by
  exact CommonPairTable.relation T sep O _ _ _ src.columns c ((oddSlot).comp src.lift)
    ((FT).rightHook.q (spinUnit 1))
    (fun y => measured_charge Z K A R read tag bar hb _ _ (src.change y))

#print axioms XuGap.NativeSchwartz.OriginalScalarColumns
#print axioms XuGap.NativeSchwartz.tagged_relation
end XuGap.NativeSchwartz
