import D4Bridge.LabelMatrix

/-! The diagonal polynomial condition is inherited from the action on the tagged fields. No tensor-orbit assumption is made on every Hilbert space vector. -/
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
    (mix : Z.mix = actualTaggedOriginalMix ρ)

include mix in
theorem tagged_matrix_move (g : Λ) (p : Bool) (w : W) (x y : J.resolution.smooth) :
    (Z.fields.form (p,w)).read 0 x y =
      (Z.fields.form (p,ρ g w)).read 0 (Z.action.transform g x) (Z.action.transform g y) := by
  have h := Z.transform g (p,w) 0 x y
  rw [mix,actualTaggedOriginalMix,Finsupp.sum_single_index (by simp),one_mul,map_zero] at h
  exact h

variable [MeasurableSpace Λ] (B : SpinKinematics Z.action)

def labelPolynomials : Prop :=
  ∀ w : W, ∃ (n : ℕ) (m : Fin n → List SpinEntry) (v : Fin n → W), ∀ g,
    ρ g w = ∑ k, spinMonomial (B.matrix g) (m k) • v k

include mix K A read tag in
theorem diagonal_from_labels (fin : labelPolynomials Z ρ B) : labelDiagonals Z B := by
  rintro ⟨p,w⟩ x
  obtain ⟨n,m,v,h⟩ := fin w
  let r := taggedMatrix Z K A R read tag p x x
  refine ⟨n,m,fun k => r (v k), fun g => ?_⟩
  rw [tagged_matrix_move Z ρ mix g, Z.action.transform_inv,
    ← tagged_matrix_read Z K A R read tag, h g,map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul]; rfl

#print axioms XuGap.NativeSchwartz.tagged_matrix_move
#print axioms XuGap.NativeSchwartz.labelPolynomials
#print axioms XuGap.NativeSchwartz.diagonal_from_labels
end XuGap.NativeSchwartz
