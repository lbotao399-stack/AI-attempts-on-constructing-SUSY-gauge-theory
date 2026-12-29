import D4Bridge.JointSectors

/-! Transport ordinary charge images through the actual even and odd labels. The descent phase rescales the preimage and leaves the identity coefficient unchanged. -/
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
local notation "fixedπ" => Classical.choose (ExistsUnique.exists (projection_exists_unique R detect even))
local notation "testπ" => Classical.choose_spec (ExistsUnique.exists (projection_exists_unique R detect even))
local notation "toW" => actualTaggedCommonEquiv Z K A R read tag
    (fixedπ) (projection_split R detect (testπ)) (testπ) detect

def wholeLabel : W ≃ₗ[ℂ] (VT) := (toW).symm

theorem whole_label_sum (w : W) :
    wholeLabel Z K A R read tag detect even w =
      actualFaithfulLabel Z K A (false,w) + actualFaithfulLabel Z K A (true,w) := by
  apply (toW).injective
  change (toW) ((toW).symm w) = _
  rw [LinearEquiv.apply_symm_apply,map_add]
  exact (projection_split R detect (testπ) w).symm.trans
    (congrArg₂ (· + ·)
      (actualTaggedCommonEquiv_single Z K A R read tag (fixedπ)
        (projection_split R detect (testπ)) (testπ) detect false w).symm
      (actualTaggedCommonEquiv_single Z K A R read tag (fixedπ)
        (projection_split R detect (testπ)) (testπ) detect true w).symm)

include hb in
theorem whole_bar (w : W) :
    (FT).bar 1 (wholeLabel Z K A R read tag detect even w) =
      descentPhase • wholeLabel Z K A R read tag detect even (bar 1 w) := by
  apply (toW).injective
  unfold wholeLabel
  rw [actualTaggedCommonEquiv_bar Z K A R read tag (fixedπ)
    (projection_split R detect (testπ)) (testπ) detect bar hb,
    map_smul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  rfl

include hb in
theorem whole_image {w : W} (hw : w ∈ LinearMap.range (bar 1)) :
    wholeLabel Z K A R read tag detect even w ∈ LinearMap.range ((FT).rightHook.q (spinUnit 1)) := by
  obtain ⟨v,rfl⟩ := hw
  have nz : descentPhase ≠ 0 := by
    intro h
    have t := descentPhase_sq
    rw [h,zero_mul] at t
    exact Complex.I_ne_zero t.symm
  rw [hook_column_one]
  exact ⟨descentPhase⁻¹ • wholeLabel Z K A R read tag detect even v, by
    rw [map_smul,whole_bar Z K A R read tag detect even bar hb,inv_smul_smul₀ nz]⟩

#print axioms XuGap.NativeSchwartz.wholeLabel
#print axioms XuGap.NativeSchwartz.whole_label_sum
#print axioms XuGap.NativeSchwartz.whole_bar
#print axioms XuGap.NativeSchwartz.whole_image
end XuGap.NativeSchwartz
