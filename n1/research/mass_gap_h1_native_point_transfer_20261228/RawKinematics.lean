import D4Bridge.LabelEquivalences
import D4Bridge.DottedThreshold

/-! Three coordinate tests and one spinor column give the kinematics used by the original sector terminal. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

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
local notation "FT" => actualFaithfulPointMultiplet Z.fields K A
local notation "VT" => ActualFaithfulFieldSpace Z.fields K A
variable (ρ : Λ →* Module.End ℂ W)
    (hCov : ∀ g i (f : SpaceTest), HasCompactSupport ⇑f → ∀ v : J.resolution.smooth,
      Z.action.transform g ((Z.fields.smear i f).act v) =
        (Z.fields.smear (i.1,ρ g i.2) (actualShapePush (Z.action.position g) f)).act
          (Z.action.transform g v))
    (mix : Z.mix = actualTaggedOriginalMix ρ)
    [MeasurableSpace Λ] (B : SpinKinematics Z.action)
    (columns : ∀ g i w, ρ g (q i w) = spinEval (B.matrix g (spinUnit i)) q (ρ g w))

    (fin : labelPolynomials Z ρ B)
    (b : W) (hb₀ : ∀ f p, R f p b = actualFreePointSmear Z.fields f p A.Bstar)
    (checks : rawAnchorChecks ρ j₀ B b)

include A read tag hq hCov mix detect even hj je hb₀ in
theorem raw_motion_iff :
    (B.chargeLaw (Z := Z) ∧ labelDiagonals Z B ∧ labelTransforms Z A B) ↔
      (∀ g i w, ρ g (q i w) = spinEval (B.matrix g (spinUnit i)) q (ρ g w)) ∧
      labelPolynomials Z ρ B ∧ rawAnchorChecks ρ j₀ B b := by
  rw [charge_columns_iff Z K A R read tag q hq ρ hCov B detect,
    label_polynomials_iff Z K A R read tag ρ B detect even mix,
    raw_anchors_iff Z K A R read tag ρ detect even mix j₀ hj je b hb₀ B]

#print axioms XuGap.NativeSchwartz.raw_motion_iff
end XuGap.NativeSchwartz
