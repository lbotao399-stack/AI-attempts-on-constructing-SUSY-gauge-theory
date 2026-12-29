import D4Bridge.LabelMotion
import D4Bridge.CommonLabel

/-! The original field element and its faithful representative have the same two compact readings. Both readings transform under the very same group element. -/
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

variable (ρ : Λ →* Module.End ℂ W)
    (detect : ∀ w : W, (∀ f p, R f p w = 0) → w = 0)
    (even : ∀ w : W, ∃ u : W, ∀ f, R f false u = R f false w ∧ R f true u = 0)
    (mix : Z.mix = actualTaggedOriginalMix ρ)

local notation "repr₀" => wholeLabel Z K A R read tag detect even

theorem whole_label_test (w : W) (f : OriginalRealCompactTest) (p : Bool) :
    (FT).smear f p ((repr₀) w) = R f p w := by
  rw [whole_label_sum,map_add,actualFaithfulLabel_real,actualFaithfulLabel_real,tag,tag]
  cases p <;> simp [read]

theorem whole_label_eq (w : W) (v : (VT)) :
    (repr₀) w = v ↔ ∀ f p, R f p w = (FT).smear f p v := by
  constructor
  · rintro rfl f p
    exact (whole_label_test Z K A R read tag detect even w f p).symm
  intro h
  apply (FT).detects
  intro f p
  rw [whole_label_test,h]

theorem whole_matrix (w : W) (x y : J.resolution.smooth) :
    (CT).point ((repr₀) w) x y = (Z.fields.form (false,w)).read 0 x y +
      (Z.fields.form (true,w)).read 0 x y := by
  rw [whole_label_sum]
  change (CT).formAt x y (_ + _) = _
  rw [map_add]
  exact congrArg₂ (· + ·) (faithful_sample Z K A (LC) _ x y) (faithful_sample Z K A (LC) _ x y)

include mix in
theorem whole_move (g : Λ) (w : W) :
    (CT).contravariant g ((repr₀) w) ((repr₀) (ρ g w)) := by
  intro x y
  rw [whole_matrix,whole_matrix,tagged_matrix_move Z ρ mix g false,
    tagged_matrix_move Z ρ mix g true]

#print axioms XuGap.NativeSchwartz.whole_label_test
#print axioms XuGap.NativeSchwartz.whole_label_eq
#print axioms XuGap.NativeSchwartz.whole_matrix
#print axioms XuGap.NativeSchwartz.whole_move
end XuGap.NativeSchwartz
