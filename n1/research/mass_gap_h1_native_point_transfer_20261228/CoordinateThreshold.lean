import D4Bridge.RawKinematics

/-! Apply the full terminal in the actual tagged representation. The two compact components determine the chart coordinates. -/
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
variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]

set_option maxHeartbeats 2400000 in
include detect even hq hb hj je hM hCov mix columns fin hb₀ checks in
theorem coordinate_threshold
    (blocks : ActualCommonFullStressBlocks (fun i => descentPhase • q i)
      (fun i => descentPhase • bar i) (actualCommonClassDeriv q bar) j₀ U (κ := 2))
    (ward : ActualOriginalStressWard (Z := Z) (fun j => (false,upperStress U j 0)))
    {v : ℂ} (hv : v ≠ 0) (a : PhysicalCircles (CT) v) :
    ∃ e : ℝ, 0 < e ∧ Z.fields.susy.P 0 Z.fields.vacuum = 0 ∧
      (∀ i, Z.fields.susy.Q i Z.fields.vacuum = 0 ∧ Z.fields.susy.bar i Z.fields.vacuum = 0) ∧
      J.HP e = 0 ∧
      (∀ v : H, J.cut e v = ⟪(Z.fields.vacuum : H),v⟫_ℂ • (Z.fields.vacuum : H)) ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ e^2 ≤ p.1^2 - ‖p.2‖^2) := by

  obtain ⟨hc,hd,ht⟩ := (raw_motion_iff Z K A R read tag detect even q hq j₀ hj je ρ hCov mix
    B b hb₀).mpr ⟨columns,fin,checks⟩
  let E := (wholeLabel Z K A R read tag detect even).symm
  have hE (f : OriginalRealCompactTest) (p : Bool) (x : (VT)) :
      (FT).smear f p x = (Z.fields.smear (p,E x) f.val).act := by
    rw [← read,← whole_label_test Z K A R read tag detect even]
    simp only [E,LinearEquiv.apply_symm_apply]
  exact source_threshold Z K A R read tag detect even q bar hq hb j₀ hj je U M hM B
    hc hd ht blocks ward E hE hv a

#print axioms XuGap.NativeSchwartz.coordinate_threshold
end XuGap.NativeSchwartz
