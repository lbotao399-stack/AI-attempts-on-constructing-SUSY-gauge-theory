import PhysicalSelection.ReadSquare
import XuGap.OriginalRNPhysicalBasisBinding851
import XuGap.OriginalRNPhysicalBasisContinuum851

/-! No encodability of the full complex label space. Work on the original
central measure and the full selected field register. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate CompactlySupported
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 5600000
set_option maxRecDepth 5200
variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι}
    [MeasurableSpace Λ] (p : Set Λ → H →L[ℂ] H) (P : ActualCentralPVM (F := F) p)
    (hDense : Dense (↑(F.generated.map S.resolution.smooth.subtype) : Set H))
    (hGround : S.cut 0 F.vacuum = F.vacuum)
    (hTrans : ∀ i (f : SpaceTest), HasCompactSupport (⇑f : Momentum → ℂ) →
      ∀ y : Momentum, ∀ v : S.resolution.smooth,
        S.translate y ((F.smear i f).act v) =
          (F.smear i (actualTestShift y f)).act (S.translate y v))
    {I J : Type} [Encodable I] [Encodable J] (L : I → Momentum → Momentum)
    (M : ι → OriginalU06HeatFamily851 S) (b : J → ι)
    (hM : ∀ i f, (F.smear i f).act = originalU06ActualSmear851 (M i) f)
    (hLin : ∀ i, ∃ A : Finset J, ∃ c : J → ℂ, ∀ u v : S.resolution.smooth,
        (F.form i).read 0 u v = ∑ j ∈ A, c j * (F.form (b j)).read 0 u v)
    (hP : ActualCentralPVMCyclicSimple (F := F) p)
    (base : ℕ → H) (B : ℕ → H →L[ℂ] H)
    (h0 : base 0 = F.vacuum)
    (hB : ∀ n A, MeasurableSet A → Commute (p A) (B n))
local notation "B0" => originalRNPhysicalHeatSeed851 L B (M ∘ b)
local notation "D" => actualCompleteSpectralSeed S B0
local notation "w" => actualOriginalSpectralVectorRoster (S := S) base B0

include hDense hGround hTrans hP h0 hB in
theorem basis_square (i : ι) (ξ : ℂ)
    (e : S.cut 0 ((M i).matrix 1 (S.cut 0 ((M i).matrix 1 F.vacuum))) = ξ • (F.vacuum : H)) :
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∃ h : ActualRNGramGood p P w l,
      let G := fun i j => actualCommonCentralRNGram p P (w i) (w j) l
      letI := actualGramFiberNorm G h.1 h.2
      letI := actualGramFiberInner G h.1 h.2
      letI := actualGramFiber_complete G h.1 h.2
      let v := actualGramFiberBasis G h.1 h.2
      let Spec := ActualRNClosureSpectrum S D v actualRNPrimitiveRoster_step
        (actualCompleteSpectralReal_mem S B0)
      let Exact := fun K : Spec => ∀ n, OriginalRNReadEq851 D K.R
        (S.read (originalRNPhysicalCutFamily851 L n))
        (K.spectrum.read (originalRNPhysicalCutFamily851 L n))
      (∃ K : Spec, Exact K) ∧ ⟪v 0,v 0⟫_ℂ = 1 ∧
      ∀ (K : Spec) (rd : Exact K),
        (∀ z, K.spectrum.cut 0 z = ⟪v 0,z⟫_ℂ • v 0) ∧
        ∀ Ω : K.spectrum.resolution.smooth, (Ω : actualGramFiber G h.1 h.2) = v 0 →
          (((originalRNPhysicalBasisContinuum851 L B M b K rd F hM hLin).point i).form.read
            0 Ω Ω)^2 = ξ := by
  have hw : w 0 = F.vacuum := (originalRNPhysicalRosterAnchor851 L (M ∘ b) base B).trans h0
  have he := read_square p P hDense hGround hTrans w D actualRNPrimitiveRoster_step
    (actualRNPrimitiveRoster_step_read base D) hw (M i) ξ e
  filter_upwards [actualRNGramGood_ae p P w hDense hGround hTrans,
    originalRNPhysicalBasisBinding851 L p P M b hM hDense hGround hTrans hP base B h0 hB,
    he] with l h exist force
  refine ⟨h,?_⟩
  let G := fun i j => actualCommonCentralRNGram p P (w i) (w j) l
  letI := actualGramFiberNorm G h.1 h.2
  letI := actualGramFiberInner G h.1 h.2
  letI := actualGramFiber_complete G h.1 h.2
  let v := actualGramFiberBasis G h.1 h.2
  obtain ⟨C,hC,hRank⟩ := exist h
  obtain ⟨unit,sq⟩ := force h
  refine ⟨⟨C,hC⟩,unit,?_⟩
  intro K rd
  have cut : OriginalRNReadEq851 D K.R (S.cut 0) (K.spectrum.cut 0) := by
    simpa only [Nat.cast_zero] using originalRNPhysicalCutRead851 L S K.spectrum D K.R rd 0
  have rank (z) : K.spectrum.cut 0 z = ⟪v 0,z⟫_ℂ • v 0 := by
    have cut' : OriginalRNReadEq851 D C.R (S.cut 0) (C.spectrum.cut 0) := by
      simpa only [Nat.cast_zero] using originalRNPhysicalCutRead851 L S C.spectrum D C.R hC 0
    have eq : K.spectrum.cut 0 = C.spectrum.cut 0 := by
      apply actualGramFiber_boundedUnique
      intro j
      obtain ⟨m,hk⟩ := cut
      obtain ⟨_,hc⟩ := cut'
      let a := originalRNPhysicalGroundIndex851 I
      have ha : (⟨S.cut 0,m⟩ : closure (range D)) =
          ⟨D a,subset_closure (mem_range_self a)⟩ :=
        Subtype.ext (originalRNPhysicalGroundCode851 L (M ∘ b) B).symm
      rw [← hk,← hc,ha,K.basis,C.basis]
    rw [eq]
    exact hRank z
  refine ⟨rank,?_⟩
  intro Ω hΩ
  let N := originalRNPhysicalBasisActualHeat851 L B M b K rd F hM hLin i
  have one : OriginalRNReadEq851 D K.R ((M i).matrix 1) (N.matrix 1) := by
    simpa only [originalU06Height851,Nat.cast_zero,add_zero,div_one] using
      originalRNPhysicalBasisHeightRead851 L B M b K rd F hM hLin i 0
  change ((originalU06RNPointRegister851 N).form.read 0 Ω Ω)^2 = ξ
  rw [originalU06RNPointRegister_read851]
  exact sq K.R K.cont.continuous K.basis K.mulClosed K.mulLaw K.spectrum N cut one rank Ω hΩ

#print axioms XuGap.NativeSchwartz.basis_square
end XuGap.NativeSchwartz
