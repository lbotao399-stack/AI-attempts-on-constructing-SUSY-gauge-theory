import PhysicalSelection.RegisteredSquareGap

/-! Every compatible measurement on the very same registry, including
both original windows and D6. The test inputs carry no square premise. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 5200000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 1800000

variable {E Y V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
    RawPair.ug RawPair.um RawPair.uf AngularReference.norm AngularReference.inner
variable {A : CurlLine V} {F : ThinCurrent A} {S : NeutralShell E Y} {ξ : ℂ}
    (C : CommonRead F S ξ) (B : RawPair C) (M : MarkedHistory C.separated)
    {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (G : ActualRNU18Registry J W Λ) {q bar : Fin 2 → Module.End ℂ W}
    (T : ThinAction F q bar)

variable [MeasurableSpace Λ]
variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]


def SectorTests : Prop :=
    ∀ (L : MatrixLabels G.sector) (b : RegistryWard G q bar)
      (U : ThinShell F.density) (R : CurrentEntries G T)
      (a : ScalarReference (actualFaithfulChart G.sector b.labels (measuredAnchors L b T U R)
        (ActualFreeLabelClosure.fromTagged G.sector.fields b.parity L.smear (fun _ _ _ => rfl))) ((actualFaithfulLabel G.sector b.labels (measuredAnchors L b T U R)) (false,T.send F.φ)))
    (_unit : T.send C.one = R.one)
    (_columns : MeasuredColumns B.a (fun j => B.op j B.mean)
      (sendWithUnit ((actualFaithfulLabel G.sector b.labels (measuredAnchors L b T U R)) (false,T.send C.one)) ((taggedSlot G.sector b.labels (measuredAnchors L b T U R) L.smear (fun _ _ _ => rfl) b.parity false).comp (T.send.comp C.inc)))
      a.angle.O ((actualFaithfulLabel G.sector b.labels (measuredAnchors L b T U R)) (false,T.send F.φ)))
    (_test : wordStress G.sector T.tensor (registryWord G)),
    0 < M.weight ∧ 0 < M.margin ∧ M.margin ≤ ξ.re ∧ 0 < ξ.re ∧
    M.margin ≤ (G.scalar (false,T.send F.φ)).re ^ 2 ∧
    (G.scalar (false,T.send F.φ))^2 = ξ ∧ G.scalar (false,T.send F.φ) ≠ 0 ∧
    bothOriginalWindows (actualFaithfulChart G.sector b.labels (measuredAnchors L b T U R)
        (ActualFreeLabelClosure.fromTagged G.sector.fields b.parity L.smear (fun _ _ _ => rfl))) ∧
    (∃ e : ActualFaithfulFieldSpace G.sector.fields b.labels (measuredAnchors L b T U R) ≃ₗ[ℂ] W,
      (∀ f p v, (actualFaithfulPointMultiplet G.sector.fields b.labels (measuredAnchors L b T U R)).smear f p v =
      (G.sector.fields.smear (p,e v) f.val).act) ∧
      OriginalD6PointDecay G.sector (nativeE1TensorLabel G.sector b.labels (measuredAnchors L b T U R) e)) ∧
    ∃ d : ℝ, 0 < d ∧ G.sector.fields.susy.P 0 G.Ω = 0 ∧
      (∀ j, G.sector.fields.susy.Q j G.Ω = 0 ∧ G.sector.fields.susy.bar j G.Ω = 0) ∧
      J.HP d = 0 ∧
      (∀ v : H, J.cut d v = ⟪(G.Ω : H),v⟫_ℂ • (G.Ω : H)) ∧
      LinearMap.range (J.cut d).toLinearMap =
        Submodule.span ℂ ({(G.Ω : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ d^2 ≤ p.1^2 - ‖p.2‖^2)

theorem square_tests (hs : (G.scalar (false,T.send F.φ))^2 = ξ) :
    SectorTests C B M G T := by
  intro L b U R a unit columns test
  exact registered_square_gap C B M L b T U R a unit columns test hs

#print axioms XuGap.NativeSchwartz.SectorTests
#print axioms XuGap.NativeSchwartz.square_tests
end XuGap.NativeSchwartz
