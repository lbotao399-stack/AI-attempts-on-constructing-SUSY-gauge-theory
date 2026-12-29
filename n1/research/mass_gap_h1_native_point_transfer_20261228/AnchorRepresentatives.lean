import D4Bridge.WholeMotion

/-! The current and the primitive are vectors in the original field space. Their compact measurements determine these vectors uniquely. -/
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

variable (j₀ : Fin 2 → Fin 2 → W)
    (hj : ∀ i j, A.J i j = Finsupp.single (false,j₀ i j) 1)
    (je : ∀ i j f, R f true (j₀ i j) = 0)

include hj je in
theorem whole_current (i j : Fin 2) :
    (repr₀) (j₀ i j) = (FT).J i j := by
  apply (whole_label_eq Z K A R read tag detect even _ _).mpr
  intro f p
  change _ = (FT).smear f p ((actualFreeRawPointMultiplet Z.fields K A).null.mkQ (A.J i j))
  rw [hj]
  change _ = (FT).smear f p (actualFaithfulLabel Z K A (false,j₀ i j))
  rw [actualFaithfulLabel_real,tag]
  cases p
  · simpa using read f false (j₀ i j)
  · simpa using je i j f

theorem whole_primitive (b : W) :
    (repr₀) b = (FT).Bstar ↔
      ∀ f p, R f p b = actualFreePointSmear Z.fields f p A.Bstar :=
  whole_label_eq Z K A R read tag detect even b _

include detect even read tag K in
theorem measured_primitive_unique :
    ∃! b : W, ∀ f p, R f p b = actualFreePointSmear Z.fields f p A.Bstar := by
  let b := (repr₀).symm (FT).Bstar
  have hb : (repr₀) b = (FT).Bstar := LinearEquiv.apply_symm_apply _ _
  refine ⟨b,(whole_primitive Z K A R read tag detect even b).mp hb,fun c hc => ?_⟩
  exact (repr₀).injective (((whole_primitive Z K A R read tag detect even c).mpr hc).trans hb.symm)

include mix in
theorem whole_transforms (g : Λ) (w : W) (u : (VT)) :
    (CT).contravariant g ((repr₀) w) u ↔ ρ g w = (repr₀).symm u := by
  have h := whole_move Z K A R read tag ρ detect even mix g w
  rw [LinearEquiv.eq_symm_apply]
  refine ⟨fun h' => ?_,fun e => e ▸ h⟩
  have par : testParity (CT) := labels_parity (fun p x => (LC).parity p (actualFaithfulRep Z K A x))
  exact unique_image par (tagged_detect Z K A R read tag) h h'

#print axioms XuGap.NativeSchwartz.whole_current
#print axioms XuGap.NativeSchwartz.whole_primitive
#print axioms XuGap.NativeSchwartz.measured_primitive_unique
#print axioms XuGap.NativeSchwartz.whole_transforms
end XuGap.NativeSchwartz
