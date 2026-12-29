import D4Bridge.ChargeStep

/-! The left spinor column law on the field space suffices for the actual Hilbert space charge law. The passage to the full domain uses only adjoints and Hilbert cyclicity. -/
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

include A read tag hq hCov columns in
theorem rotated_charge_word (g : Λ) (i : Fin 2) (l : List (Z.fields.fields univ)) :
    Z.coreQ (B.matrix g (spinUnit i)) (Z.action.transform g (Z.fields.word l)) =
      Z.action.transform g (Z.fields.susy.Q i (Z.fields.word l)) := by
  induction l with
  | nil =>
    have fix : Z.action.transform g Z.fields.vacuum = Z.fields.vacuum :=
      Subtype.ext (Z.fixed g)
    have zero : Z.action.transform g 0 = 0 := map_zero (moveCore Z.action g)
    rw [ContinuumFields.word,fix,(Z.vacuum_susy i).1,zero]
    simp only [ContinuumSector.coreQ,spinEval,LinearMap.add_apply,LinearMap.smul_apply,
      (Z.vacuum_susy 0).1,(Z.vacuum_susy 1).1,smul_zero,add_zero]
  | cons a l ih =>
    obtain ⟨⟨p,w⟩,f,hf,_,ha⟩ := a.property
    rw [ContinuumFields.word,ha]
    exact compact_charge_step Z K A R read tag q hq ρ hCov B columns g i p w f hf _ ih

include A read tag hq hCov columns in
theorem charge_law_from_labels : B.chargeLaw (Z := Z) := by
  intro g i x
  apply rotated_charge_extend Z g (B.matrix g (spinUnit i)) i _ x
  let T := moveCore Z.action g
  let D : Module.End ℂ J.resolution.smooth :=
    Z.coreQ (B.matrix g (spinUnit i)) * T - T * Z.fields.susy.Q i
  have ker : Z.fields.generated ≤ LinearMap.ker D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr
      (rotated_charge_word Z K A R read tag q hq ρ hCov B columns g i l))
  intro y hy
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (ker hy))

#print axioms XuGap.NativeSchwartz.rotated_charge_word
#print axioms XuGap.NativeSchwartz.charge_law_from_labels
end XuGap.NativeSchwartz
