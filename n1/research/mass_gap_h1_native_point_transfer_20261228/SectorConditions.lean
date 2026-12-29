import D4Bridge.CoordinateThreshold

/-! Fix the spectral carrier and compact covariance once, before supplying the FZ measurements. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (Z : ContinuumSector J Λ (Bool × W))
    (ρ : Λ →* Module.End ℂ W)
    (tag : ∀ i, Z.fields.parity i = i.1)
    [MeasurableSpace Λ] [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ]
    [SecondCountableTopology Λ]

/-- Quantify the original field data after fixing the sector. The supplied stress and circle
arguments refer to its own smears, parity, action and joint spectral measure. -/
def thresholdForLabels : Prop :=
  ∀ (K : ActualOperators8Labels Z.fields) (A : ActualFreeFZAnchors Z.fields)
    (R : OriginalRealCompactTest → Bool → W →ₗ[ℂ] Module.End ℂ J.resolution.smooth)
    (read : ∀ f p w, R f p w = (Z.fields.smear (p,w) f.val).act)
    (_detect : ∀ w : W, (∀ f p, R f p w = 0) → w = 0)
    (_even : ∀ w : W, ∃ u : W, ∀ f, R f false u = R f false w ∧ R f true u = 0)
    (q bar : Fin 2 → Module.End ℂ W)
    (_hq : ∀ i p w, K.qLabel i (p,w) = (!p,q i w))
    (_hb : ∀ i p w, K.barLabel i (p,w) = (!p,bar i w))
    (j₀ : Fin 2 → Fin 2 → W)
    (_hj : ∀ i j, A.J i j = Finsupp.single (false,j₀ i j) 1)
    (_je : ∀ i j f, R f true (j₀ i j) = 0)
    (U : SpinStress W)
    (M : W →ₛₗ[starRingEnd ℂ] W)
    (_hM : ∀ p w, Z.fields.conjugate (p,w) = (p,M w))
    (B : SpinKinematics Z.action)
    (_columns : ∀ g i w, ρ g (q i w) = spinEval (B.matrix g (spinUnit i)) q (ρ g w))

    (_fin : labelPolynomials Z ρ B)
    (b : W) (_hb₀ : ∀ f p, R f p b = actualFreePointSmear Z.fields f p A.Bstar)
    (_checks : rawAnchorChecks ρ j₀ B b)
    (_blocks : ActualCommonFullStressBlocks (fun i => descentPhase • q i)
      (fun i => descentPhase • bar i) (actualCommonClassDeriv q bar) j₀ U (κ := 2))
    (_ward : ActualOriginalStressWard (Z := Z) (fun j => (false,upperStress U j 0)))
    {v : ℂ} (_hv : v ≠ 0) (_a : PhysicalCircles (actualFaithfulChart Z K A (ActualFreeLabelClosure.fromTagged Z.fields tag R read)) v),
    ∃ e : ℝ, 0 < e ∧ Z.fields.susy.P 0 Z.fields.vacuum = 0 ∧
      (∀ i, Z.fields.susy.Q i Z.fields.vacuum = 0 ∧ Z.fields.susy.bar i Z.fields.vacuum = 0) ∧
      J.HP e = 0 ∧
      (∀ v : H, J.cut e v = ⟪(Z.fields.vacuum : H),v⟫_ℂ • (Z.fields.vacuum : H)) ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ e^2 ≤ p.1^2 - ‖p.2‖^2)


theorem label_threshold_of_covariance
    (hCov : ∀ g i (f : SpaceTest), HasCompactSupport ⇑f → ∀ v : J.resolution.smooth,
      Z.action.transform g ((Z.fields.smear i f).act v) =
        (Z.fields.smear (i.1,ρ g i.2) (actualShapePush (Z.action.position g) f)).act
          (Z.action.transform g v))
    (mix : Z.mix = actualTaggedOriginalMix ρ) :
    thresholdForLabels Z ρ tag := by
  intro K A R read detect even q bar hq hb j₀ hj je U M hM B columns fin b hb₀ checks
    blocks ward v hv a
  exact coordinate_threshold Z K A R read tag detect even q bar hq hb j₀ hj je U M hM
    ρ hCov mix B columns fin b hb₀ checks blocks ward hv a

#print axioms XuGap.NativeSchwartz.thresholdForLabels
#print axioms XuGap.NativeSchwartz.label_threshold_of_covariance
end XuGap.NativeSchwartz
