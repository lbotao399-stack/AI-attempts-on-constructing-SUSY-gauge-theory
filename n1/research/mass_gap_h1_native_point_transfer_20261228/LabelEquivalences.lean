import D4Bridge.ChargePullback
import D4Bridge.RawActions

/-! Both switches are reversible on the original representation. Hilbert cyclicity detects the unbounded charge. Compact real tests detect the field column. -/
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

local notation "LC" => ActualFreeLabelClosure.fromTagged Z.fields tag R read
local notation "CT" => actualFaithfulChart Z K A (LC)
local notation "FT" => actualFaithfulPointMultiplet Z.fields K A
local notation "VT" => ActualFaithfulFieldSpace Z.fields K A

variable (q : Fin 2 → Module.End ℂ W)
    (hq : ∀ i p w, K.qLabel i (p,w) = (!p,q i w))

variable (ρ : Λ →* Module.End ℂ W)
    (hCov : ∀ g i (f : SpaceTest), HasCompactSupport ⇑f → ∀ v : J.resolution.smooth,
      Z.action.transform g ((Z.fields.smear i f).act v) =
        (Z.fields.smear (i.1,ρ g i.2) (actualShapePush (Z.action.position g) f)).act
          (Z.action.transform g v))
    [MeasurableSpace Λ] (B : SpinKinematics Z.action)
    (columns : ∀ g i w, ρ g (q i w) = spinEval (B.matrix g (spinUnit i)) q (ρ g w))

variable (detect : ∀ w : W, (∀ f p, R f p w = 0) → w = 0)
    (even : ∀ w : W, ∃ u : W, ∀ f, R f false u = R f false w ∧ R f true u = 0)
    (mix : Z.mix = actualTaggedOriginalMix ρ)
local notation "repr₀" => wholeLabel Z K A R read tag detect even

include hq read tag A hCov detect in
theorem charge_columns_iff :
    B.chargeLaw (Z := Z) ↔ ∀ g i w,
      ρ g (q i w) = spinEval (B.matrix g (spinUnit i)) q (ρ g w) := by
  refine ⟨fun hl g i w => ?_,charge_law_from_labels Z K A R read tag q hq ρ hCov B⟩
  apply readings_ext R detect
  intro f p
  rw [read,read]
  simpa only [Bool.not_not] using
    compact_column_read Z K A R read tag q hq ρ hCov B hl g i (!p) w f.val f.property.1

include mix K A read tag detect even in
theorem label_polynomials_iff :
    labelDiagonals Z B ↔ labelPolynomials Z ρ B := by
  refine ⟨fun hd w => ?_,diagonal_from_labels Z K A R read tag ρ mix B⟩
  have par : testParity (CT) := labels_parity (fun p x => (LC).parity p (actualFaithfulRep Z K A x))
  have det := tagged_detect Z K A R read tag
  have cover := faithful_cover Z K A (LC)
  have poly := (diagonal_labels cover).mpr hd
  obtain ⟨n,m,v,h⟩ := point_expansion par det cover poly ((repr₀) w)
  refine ⟨n,m,fun k => (repr₀).symm (v k),fun g => ?_⟩
  apply (repr₀).injective
  rw [← action_image par det cover (whole_move Z K A R read tag ρ detect even mix g w),h g]
  simp only [map_sum,map_smul,LinearEquiv.apply_symm_apply]

#print axioms XuGap.NativeSchwartz.charge_columns_iff
#print axioms XuGap.NativeSchwartz.label_polynomials_iff
end XuGap.NativeSchwartz
