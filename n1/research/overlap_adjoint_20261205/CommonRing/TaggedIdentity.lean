import CommonRing.ScalarReference
import CommonRing.TagRing
import D4Bridge.FaithfulAnchors
import XuGap.NativeActualChiralScalarPoint947
import XuGap.ActualFaithfulChartAllTests
import XuGap.ActualFaithfulChartReality

/-! Use the actual point reading at the origin on the supplied vacuum. Both charged slots use the very same label map. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 900000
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
variable (bar : Fin 2 → Module.End ℂ W)
    (hb : ∀ i p w, K.barLabel i (p,w) = (!p,bar i w))
local notation "label" => actualFaithfulLabel Z K A
local notation "evenSlot" => taggedSlot Z K A R read tag false
local notation "oddSlot" => taggedSlot Z K A R read tag true
local notation "LC" => ActualFreeLabelClosure.fromTagged Z.fields tag R read
local notation "CT" => actualFaithfulChart Z K A (LC)
variable [MeasurableSpace Λ] [IsTopologicalGroup Λ] [BorelSpace Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
attribute [local instance] AngularReference.norm AngularReference.inner

def tagged_identity (i j : W)
    (scalar : ∀ f, R f false i = (A.fz f).scalar)
    (one : ∀ f, R f false j = (∫ x, f.val x) • 1)
    (a : ScalarReference (CT) (label (false,i)))
    (src : OriginalScalarColumns T Z K A R read tag bar a.angle.O i j)
    (v : ℂ)
    (vac : (Z.fields.form (false,i)).read 0 Z.fields.vacuum Z.fields.vacuum = v)
    (pos : 0 < ξ.re) (square : v ^ 2 = ξ) (c : FinitePart) :
    MeasuredSectorReference (CT) := by
  let D := ActualFreeScalarAnchors.fromLabels Z A (false,i) (false,j) (tag _) (tag _)
    (fun g => (read g false i).symm.trans (scalar g))
    (fun g => (read g false j).symm.trans (one g))
  have det : slotDetection (CT) := detect_of_real_tests
    (actualFaithfulChart_realTests Z K A (LC)) (actualFaithfulChart_allTests Z K A (LC))
  have hs : PointScalar (FT) (label (false,i)) := faithful_scalar Z K A D
  have hu : ScalarIdentity (FT) (label (false,j)) := faithful_one Z K A D
  have hn : (CT).normalizedUnit (label (false,j)) := faithful_mass Z K A (LC) D
  have hv : (CT).mean (label (false,i)) = v :=
    (actualFaithfulScalar_point_label Z K A (LC) D (false,i) rfl _ _).trans vac
  exact a.complete det hs hu hn c pos ((congrArg (· ^ 2) hv).trans square) _
    (tagged_relation T Z K A R read tag bar hb a.angle.sep a.angle.O i j src c)

#print axioms XuGap.NativeSchwartz.tagged_identity
end XuGap.NativeSchwartz
