import CommonRing.TaggedIdentity
import CommonRing.TaggedSquare
import OddShell.OriginalGap

/-! The same original stress and angular reference on the observed scalar pair. No separate Wilson identity or prescribed radial extension is required. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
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
    (detect : ∀ w : W, (∀ f p, R f p w = 0) → w = 0)
    (even : ∀ w : W, ∃ u : W, ∀ f, R f false u = R f false w ∧ R f true u = 0)
    (q bar : Fin 2 → Module.End ℂ W)
    (hq : ∀ i p w, K.qLabel i (p,w) = (!p,q i w))
    (hb : ∀ i p w, K.barLabel i (p,w) = (!p,bar i w))
    (j₀ : Fin 2 → Fin 2 → W)
    (hj : ∀ i j, A.J i j = Finsupp.single (false,j₀ i j) 1)
    (je : ∀ i j f, R f true (j₀ i j) = 0)
    (U : SpinStress W)
    (M : W →ₛₗ[starRingEnd ℂ] W)
    (hM : ∀ p w, Z.fields.conjugate (p,w) = (p,M w))

local notation "LC" => ActualFreeLabelClosure.fromTagged Z.fields tag R read
local notation "CT" => actualFaithfulChart Z K A (LC)

variable [MeasurableSpace Λ] [IsTopologicalGroup Λ] [BorelSpace Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
local notation "label" => actualFaithfulLabel Z K A
attribute [local instance] AngularReference.norm AngularReference.inner

include detect even hq hb hj je hM in
theorem gap_from_common_columns
    (blocks : ActualCommonFullStressBlocks (fun i => descentPhase • q i)
      (fun i => descentPhase • bar i) (actualCommonClassDeriv q bar) j₀ U (κ := 2))
    (ward : ActualOriginalStressWard (Z := Z) (fun j => (false,upperStress U j 0)))
    (i j : W)
    (scalar : ∀ f, R f false i = (A.fz f).scalar)
    (one : ∀ f, R f false j = (∫ x, f.val x) • 1)
    (a : ScalarReference (CT) (label (false,i)))
    (src : OriginalScalarColumns T Z K A R read tag bar a.angle.O i j)
    (shell : CutSamples a (false,i))
    (pos : 0 < ξ.re) :
    bothOriginalWindows (CT) ∧
    (∃ e : ActualFaithfulFieldSpace Z.fields K A ≃ₗ[ℂ] W,
      (∀ f p v, (actualFaithfulPointMultiplet Z.fields K A).smear f p v =
      (Z.fields.smear (p,e v) f.val).act) ∧
      OriginalD6PointDecay Z (nativeE1TensorLabel Z K A e)) ∧
    ∃ d : ℝ, 0 < d ∧ Z.fields.susy.P 0 Z.fields.vacuum = 0 ∧
      (∀ j, Z.fields.susy.Q j Z.fields.vacuum = 0 ∧ Z.fields.susy.bar j Z.fields.vacuum = 0) ∧
      J.HP d = 0 ∧
      (∀ v : H, J.cut d v = ⟪(Z.fields.vacuum : H),v⟫_ℂ • (Z.fields.vacuum : H)) ∧
      LinearMap.range (J.cut d).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ d^2 ≤ p.1^2 - ‖p.2‖^2) := by
  obtain ⟨c⟩ := FinitePart.exists_extension
  exact gap_from_original_reference Z K A R read tag detect even q bar hq hb
    j₀ hj je U M hM blocks ward
    (tagged_identity T Z K A R read tag bar hb i j scalar one a src _ rfl pos
      (tagged_square T Z K A R read tag bar hb i j scalar one a src shell) c)

#print axioms XuGap.NativeSchwartz.gap_from_common_columns
end XuGap.NativeSchwartz
