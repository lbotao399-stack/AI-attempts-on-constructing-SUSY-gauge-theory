import SelectedSector.SurveyCut

/-! One collection of common readings and one heat register apply
simultaneously on an increasing collection of measurable patches. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 3500000

open NativeSchwartz
variable {H W L I J Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    [Encodable I] [Encodable J] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ}
variable {D : Heat F L I J} {X : ℕ → ActualGroundAtom F}
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J₀ : Current Q bar s}
    {Z : Catalogue W} {a : OriginalRealCompactTest} {R : Bundle D X C}

variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {ξ ξP : ℂ} {P : Periodic A ξ ξP}
    {I₀ : Labels b q bar} {X₀ : Sites} {g : G}

variable [MeasurableSpace L]
variable {B : SpinKinematics D.P.action} (N : Laws J₀ F) (O : SpinRegister D J₀ B)
variable {α : Type} {ρ : SphereLaw} {G₀ : SphereFlows α}
    {E₀ : Type} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
    {A₀ : AngleModes ρ G₀ E₀} {m : ℕ} {T₀ : SlotTable E₀ W m}
    (h : CommonLab J₀ D.a D.z B.matrix D.P.action.positionEntry O.axis I₀ neutral X₀ A₀ T₀)
variable [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L]
    [SecondCountableTopology L]

omit [FiniteDimensional ℂ V] in
theorem CommonSurvey.gaps (t : CommonSurvey R J₀ Z a)
    (ha : (∫ x, a.val x) = 1)
    (sq : S.cut 0 (ordered F (false,s) a a) = ξ • (F.vacuum:H))
    (empty : h.ward.empty ξ) (b₀ : SignedSurface F J₀ O.axis A₀ (T₀.extend h.slots.read) (commonTests F))
    (sh : ScalarShell b q neutral) (hn : ξ ≠ 0) :
    Exhaustion R N ξ ∧ (∀ᵐ l ∂C.ν, ∃ d, RegisteredGap R N ξ d l) := by
  suffices he : Exhaustion R N ξ from ⟨he,he.conull N⟩
  apply t.exhaust N hn
  filter_upwards [t.of_cut N ha sq] with l hl
  exact ⟨hl,hl.from_lab N O h empty b₀ sh hn⟩

#print axioms XuGap.SelectedSector.CommonSurvey.gaps
end XuGap.SelectedSector
