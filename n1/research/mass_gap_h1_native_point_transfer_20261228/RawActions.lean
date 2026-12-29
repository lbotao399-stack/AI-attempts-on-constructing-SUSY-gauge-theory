import D4Bridge.AnchorRepresentatives

/-! The three transformations of the two anchors can be checked on their field coordinates before taking point matrix elements. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

section
variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (ρ : Λ →* Module.End ℂ W) (j₀ : Fin 2 → Fin 2 → W)
    [MeasurableSpace Λ] {T : LorentzAction J Λ} (B : SpinKinematics T)

def rawCurrentImage (g : Λ) : Prop :=
  ∀ i j, let u := B.row g (spinUnit i,spinUnit j)
         ρ g (j₀ i j) = spinColumn (fun k => spinColumn (j₀ k)) u.1 u.2

def rawAnchorChecks (b : W) : Prop :=
  ∃ d u w : Λ, B.matrix d = torusSpin spinFrequency ∧ B.matrix u = upperSpin 1 ∧
    B.matrix w (spinUnit 0) = spinUnit 1 ∧
    (rawCurrentImage ρ j₀ B d ∧ ρ d b = (conj spinFrequency)^4 • b) ∧
    (rawCurrentImage ρ j₀ B u ∧ ρ u b = (conj (1 : ℂ))^4 • b) ∧ rawCurrentImage ρ j₀ B w
end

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

variable (b : W) (hb : ∀ f p, R f p b = actualFreePointSmear Z.fields f p A.Bstar)
    [MeasurableSpace Λ] (B : SpinKinematics Z.action)

include mix detect even hj je in
theorem raw_current_iff (g : Λ) :
    axialTable (CT) B g ↔ rawCurrentImage ρ j₀ B g := by
  have h := whole_current Z K A R read tag detect even j₀ hj je
  have hu (i j : Fin 2) : (repr₀).symm ((FT).J i j) = j₀ i j := by
    rw [← h,LinearEquiv.symm_apply_apply]
  unfold axialTable rawCurrentImage
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rw [← h i j,whole_transforms Z K A R read tag ρ detect even mix g,
    ← LinearEquiv.coe_coe,PointMultiplet.axialState_map]
  simp only [PointMultiplet.axialForm,LinearEquiv.coe_coe,hu]

include mix detect even hj je hb in
theorem raw_line_iff (g : Λ) (t : ℂ) :
    lineTable (CT) B g t ↔ rawCurrentImage ρ j₀ B g ∧ ρ g b = (conj t)^4 • b := by
  have h := (whole_primitive Z K A R read tag detect even b).mpr hb
  rw [lineTable,raw_current_iff Z K A R read tag ρ detect even mix j₀ hj je B,← h,
    whole_transforms Z K A R read tag ρ detect even mix,map_smul,LinearEquiv.symm_apply_apply]

include K read tag mix detect even hj je hb in
theorem raw_anchors_iff :
    labelTransforms Z A B ↔ rawAnchorChecks ρ j₀ B b := by
  rw [← faithful_transforms Z K A (LC) B]
  simp only [threeTransforms, rawAnchorChecks,
    raw_line_iff Z K A R read tag ρ detect even mix j₀ hj je b hb B,
    raw_current_iff Z K A R read tag ρ detect even mix j₀ hj je B]

#print axioms XuGap.NativeSchwartz.rawCurrentImage
#print axioms XuGap.NativeSchwartz.rawAnchorChecks
#print axioms XuGap.NativeSchwartz.raw_current_iff
#print axioms XuGap.NativeSchwartz.raw_line_iff
#print axioms XuGap.NativeSchwartz.raw_anchors_iff
end XuGap.NativeSchwartz
