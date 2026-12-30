import ReflectedPair.PhysicalRows
import PhysicalSelection.MeasuredSector

/-! Apply the signed estimate before selecting a component. All readings,
the Ward identities and the nonzero scalar are on the same registry. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate CompactlySupported
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 10500000
set_option maxRecDepth 7600
set_option synthInstance.maxHeartbeats 1800000

variable {E Y V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
    RawPair.ug RawPair.um RawPair.uf
variable {A : CurlLine V} {F : ThinCurrent A} {S : NeutralShell E Y} {ξ : ℂ}
    {C : CommonRead F S ξ}
    {H W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] {J : JointSpectrum H}
    {U : Type} [AddCommGroup U] [Module ℂ U] {K : OriginalU11RawFlux851 (V := U) J}
    {Z : ContinuumFields J.resolution (Bool × W)}
    {M : Bool × W → OriginalU06HeatFamily851 J}
    {b : Fin 2 → Module.End ℂ W} {lam : ℂ} {q : Fin 2 → Module.End ℂ W} {c : ℂ}
    {T : ThinAction F (originalFZLowerQ851 b lam c) (originalFZLowerBar851 q c)}

    {P₀ D₀ : Type} {period : Filter P₀} {cutoff : Filter D₀}
    {s : P₀ → D₀ → ActualU1ResidualStage}
    (R : ReflectedInputs C K Z M q c T period cutoff s)

variable (conjugate : ∀ i p w, originalU11PointHeatMatrix851 K (M (p,w))
  (M (!p,originalPrimaryAdjointLabel851 b lam c i w)) p (K.bar i) (K.q i))


variable (B : RawPair C) (N : MarkedHistory C.separated)
    {Λ Δ I Aidx : Type} [Group Δ] [TopologicalSpace Δ] [MeasurableSpace Δ]
    [IsTopologicalGroup Δ] [BorelSpace Δ] [LocallyCompactSpace Δ] [SecondCountableTopology Δ]
    [MeasurableSpace Λ] {p : Set Λ → H →L[ℂ] H} (P : ActualCentralPVM (F := Z) p)
    [Encodable I] [Encodable Aidx] [Nonempty Aidx]
    (D : PhysicalCatalogue Z p I Aidx Δ) {O : ℕ → H →L[ℂ] H} (slab : SlabLimits Z p O)

local notation "gen" => PhysicalPair.generators (R.physical B)
local notation "Bg" => D.groupSeed gen
local notation "B0" => D.heatList gen M
local notation "seed" => actualCompleteSpectralSeed J B0
local notation "w" => D.roster gen M O
local notation "L" => D.positions
local notation "sc" => (false,T.send F.φ)
local notation "ch" => physical_charge_mem Z D.T D.g D.A (gen 0) M D.b

include slab conjugate in
theorem ReflectedInputs.selected :
    0 < N.margin ∧ N.margin ≤ ξ.re ∧ 0 < ξ.re ∧
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∃ h : ActualRNGramGood p P w l,
      let G := fun i j => actualCommonCentralRNGram p P (w i) (w j) l
      letI := actualGramFiberNorm G h.1 h.2
      letI := actualGramFiberInner G h.1 h.2
      letI := actualGramFiber_complete G h.1 h.2
      let v := actualGramFiberBasis G h.1 h.2
      ∃ κ : ActualRNClosureSpectrum J seed v actualRNPrimitiveRoster_step
          (actualCompleteSpectralReal_mem J B0),
      ∃ rd : ∀ n, OriginalRNReadEq851 seed κ.R (J.read (originalRNPhysicalCutFamily851 L n))
          (κ.spectrum.read (originalRNPhysicalCutFamily851 L n)),
      let band := originalRNPhysicalReadBand851 L J κ.spectrum seed κ.R
          (originalRNPhysicalCutReadOld851 L J κ.spectrum seed κ.R rd)
      ∃ A : ActualRNU18Registry κ.spectrum W Δ,
        A.F = originalRNPhysicalBasisContinuum851 L Bg M D.b κ rd Z (R.physical B).smear D.span ∧
        (A.Ω : actualGramFiber G h.1 h.2) = v 0 ∧
        A.A.P = D.T.P ∧ A.A.G = D.T.G ∧ A.a = D.a ∧ A.z = D.z ∧
        A.Q = originalRNPhysicalSelectedChargeFamily851 Z gen κ band ch false ∧
        A.B = originalRNPhysicalSelectedChargeFamily851 Z gen κ band ch true ∧
        A.T = originalRNPhysicalBasisGrade851 L Bg M D.b κ Z (physical_sign_code I)
          (physical_code Z D.T D.g D.A (gen 0)) ∧
        (∀ u, κ.spectrum.cut 0 u = ⟪v 0,u⟫_ℂ • v 0) ∧
        RegistryWard A (originalFZLowerQ851 b lam c) (originalFZLowerBar851 q c) ∧
        (∀ p j k u v, ∃ l : W →ₗ[ℂ] ℂ, ∀ a, originMatrix A.sector (p,a) j k u v = l a) ∧
        (A.scalar sc)^2 = ξ ∧ A.scalar sc ≠ 0 ∧
        N.margin ≤ (A.scalar sc).re ^ 2 ∧ SectorTests C B N A T := by
  exact measured_sector (R.physical B) conjugate B N P D slab

#print axioms XuGap.NativeSchwartz.ReflectedInputs.selected
end XuGap.NativeSchwartz
