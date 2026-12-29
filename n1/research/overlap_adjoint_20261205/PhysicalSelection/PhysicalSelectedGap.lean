import PhysicalSelection.PhysicalPair
import PhysicalSelection.SectorTests

/-! The central sample, spectrum, vacuum and point scalar are all shared.
The selected square precedes every further choice of sector tests. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate CompactlySupported
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 5400000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 1800000

variable {E Y V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
    RawPair.ug RawPair.um RawPair.uf
variable {A : CurlLine V} {F : ThinCurrent A} {S : NeutralShell E Y} {ξ : ℂ}
    {C : CommonRead F S ξ} (B : RawPair C) (N : MarkedHistory C.separated)
    {H W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] {J : JointSpectrum H}
    {U : Type} [AddCommGroup U] [Module ℂ U] {K : OriginalU11RawFlux851 (V := U) J}
    {Z : ContinuumFields J.resolution (Bool × W)}
    {M : Bool × W → OriginalU06HeatFamily851 J}
    {Q : Fin 2 → Module.End ℂ W} {q : Fin 2 → Module.End ℂ W} {c : ℂ}
    {T : ThinAction F Q (originalFZLowerBar851 q c)}

    (R : PhysicalPair C K Z M q c T)
    {Λ Δ : Type} [Group Δ] [TopologicalSpace Δ] [MeasurableSpace Δ]
    [IsTopologicalGroup Δ] [BorelSpace Δ] [LocallyCompactSpace Δ] [SecondCountableTopology Δ]
    [MeasurableSpace Λ] (p : Set Λ → H →L[ℂ] H) (P : ActualCentralPVM (F := Z) p)
    (hDense : Dense (↑(Z.generated.map J.resolution.smooth.subtype) : Set H))
    (hTrans : ∀ i (f : SpaceTest), HasCompactSupport (⇑f : Momentum → ℂ) →
      ∀ y : Momentum, ∀ v : J.resolution.smooth,
        J.translate y ((Z.smear i f).act v) =
          (Z.smear i (actualTestShift y f)).act (J.translate y v))
    {I Aidx : Type} [Encodable I] [Encodable Aidx] (Lpos : I → Momentum → Momentum)
    (b : Aidx → Bool × W)
    (hLin : ∀ i, ∃ A : Finset Aidx, ∃ c : Aidx → ℂ, ∀ u v : J.resolution.smooth,
        (Z.form i).read 0 u v = ∑ j ∈ A, c j * (Z.form (b j)).read 0 u v)
    (hP : ActualCentralPVMCyclicSimple (F := Z) p)
    (base : ℕ → H) (Bseed : ℕ → H →L[ℂ] H)
    (h0 : base 0 = Z.vacuum)
    (hB : ∀ n A, MeasurableSet A → Commute (p A) (Bseed n))
local notation "B0" => originalRNPhysicalHeatSeed851 Lpos Bseed (M ∘ b)
local notation "D" => actualCompleteSpectralSeed J B0
local notation "w" => actualOriginalSpectralVectorRoster (S := J) base B0

local notation "sc" => (false,T.send F.φ)

include hDense hTrans hP h0 hB in
theorem physical_selected_gap :
    0 < N.margin ∧ N.margin ≤ ξ.re ∧ 0 < ξ.re ∧
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∃ h : ActualRNGramGood p P w l,
      let G := fun i j => actualCommonCentralRNGram p P (w i) (w j) l
      letI := actualGramFiberNorm G h.1 h.2
      letI := actualGramFiberInner G h.1 h.2
      letI := actualGramFiber_complete G h.1 h.2
      let v := actualGramFiberBasis G h.1 h.2
      let Spec := ActualRNClosureSpectrum J D v actualRNPrimitiveRoster_step
        (actualCompleteSpectralReal_mem J B0)
      let Exact := fun K : Spec => ∀ n, OriginalRNReadEq851 D K.R
        (J.read (originalRNPhysicalCutFamily851 Lpos n))
        (K.spectrum.read (originalRNPhysicalCutFamily851 Lpos n))
      (∃ K : Spec, Exact K) ∧ ⟪v 0,v 0⟫_ℂ = 1 ∧
      ∀ (K : Spec) (rd : Exact K),
        (∀ z, K.spectrum.cut 0 z = ⟪v 0,z⟫_ℂ • v 0) ∧
        (∃ Ω : K.spectrum.resolution.smooth, (Ω : actualGramFiber G h.1 h.2) = v 0 ∧
          (((originalRNPhysicalBasisContinuum851 Lpos Bseed M b K rd Z R.smear hLin).point sc).form.read
            0 Ω Ω)^2 = ξ ∧
          N.margin ≤ (((originalRNPhysicalBasisContinuum851 Lpos Bseed M b K rd Z R.smear hLin).point sc).form.read
            0 Ω Ω).re ^ 2) ∧
        ∀ A : ActualRNU18Registry K.spectrum W Δ,
          A.F = originalRNPhysicalBasisContinuum851 Lpos Bseed M b K rd Z R.smear hLin →
          (A.Ω : actualGramFiber G h.1 h.2) = v 0 →
          (A.scalar sc)^2 = ξ ∧ A.scalar sc ≠ 0 ∧ SectorTests C B N A T := by
  obtain ⟨_,hm,hle,hpos⟩ := N.positive
  refine ⟨hm,hle,hpos,?_⟩
  have result := basis_square p P hDense R.ground hTrans Lpos M b R.smear hLin hP base Bseed h0 hB
    sc ξ (PhysicalPair.roster B R)
  filter_upwards [result] with l hl
  obtain ⟨h,hr⟩ := hl
  refine ⟨h,?_⟩
  let G := fun i j => actualCommonCentralRNGram p P (w i) (w j) l
  letI := actualGramFiberNorm G h.1 h.2
  letI := actualGramFiberInner G h.1 h.2
  letI := actualGramFiber_complete G h.1 h.2
  let v := actualGramFiberBasis G h.1 h.2
  obtain ⟨exist,unit,force⟩ := hr
  refine ⟨exist,unit,?_⟩
  intro κ rd
  obtain ⟨rank,square⟩ := force κ rd
  have fix : κ.spectrum.cut 0 (v 0) = v 0 := by rw [rank,unit,one_smul]
  let Ω : κ.spectrum.resolution.smooth := ⟨v 0,by
    have mem := κ.spectrum.cut_smooth 0 (v 0)
    rwa [fix] at mem⟩
  have sq := square Ω rfl
  refine ⟨rank,⟨Ω,rfl,sq,hle.trans ?_⟩,?_⟩
  · refine (congrArg Complex.re sq).symm.le.trans ?_
    rw [pow_two,Complex.mul_re,pow_two]
    exact sub_le_self _ (mul_self_nonneg _)
  intro A hF hΩ
  have same : (A.scalar sc)^2 = ξ := by
    change ((A.F.point sc).form.read 0 A.Ω A.Ω)^2 = ξ
    rw [hF]
    exact square A.Ω hΩ
  refine ⟨same,?_,square_tests C B N A T same⟩
  intro hz
  rw [hz,zero_pow (by decide : 2 ≠ 0)] at same
  rw [← same] at hpos
  exact lt_irrefl _ hpos

#print axioms XuGap.NativeSchwartz.physical_selected_gap
end XuGap.NativeSchwartz
