import PhysicalSelection.ScalarHeat
import PhysicalSelection.ClosedVacuum

/-! Only the zero cut and the unit-time heat matrix are needed.
Their selected product is forced by the original multiplication law. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate CompactlySupported
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2600000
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
    (w : ℕ → H) (B : ℕ → H →L[ℂ] H) (r : ℕ → ℕ → ℕ)
    (hr : ∀ n i, w (r n i) = B n (w i)) (hw : w 0 = F.vacuum)

include hDense hGround hTrans hr hw in
theorem read_square (M : OriginalU06HeatFamily851 S) (ξ : ℂ)
    (e : S.cut 0 (M.matrix 1 (S.cut 0 (M.matrix 1 F.vacuum))) = ξ • (F.vacuum : H)) :
    ∀ᵐ l ∂actualCommonCenterMeasure p P, ∀ h : ActualRNGramGood p P w l,
      let G := fun i j => actualCommonCentralRNGram p P (w i) (w j) l
      letI := actualGramFiberNorm G h.1 h.2
      letI := actualGramFiberInner G h.1 h.2
      letI := actualGramFiber_complete G h.1 h.2
      let v := actualGramFiberBasis G h.1 h.2
      let K := actualGramFiber G h.1 h.2
      ⟪v 0,v 0⟫_ℂ = 1 ∧
      ∀ R : closure (range B) → K →L[ℂ] K,
        Continuous R →
        (∀ n i, R ⟨B n,subset_closure (mem_range_self n)⟩ (v i) = v (r n i)) →
        ∀ mul : ∀ x y : closure (range B), (x:H →L[ℂ] H) * (y:H →L[ℂ] H) ∈ closure (range B),
        (∀ x y : closure (range B), R ⟨(x:H →L[ℂ] H) * (y:H →L[ℂ] H),mul x y⟩ = R x * R y) →
        ∀ (J : JointSpectrum K) (N : OriginalU06HeatFamily851 J),
          OriginalRNReadEq851 B R (S.cut 0) (J.cut 0) →
          OriginalRNReadEq851 B R (M.matrix 1) (N.matrix 1) →
          (∀ z, J.cut 0 z = ⟪v 0,z⟫_ℂ • v 0) →
          ∀ Ω : J.resolution.smooth, (Ω:K) = v 0 → originalU06Read851 N 0 Ω Ω ^ 2 = ξ := by
  let X := S.cut 0 * M.matrix 1
  filter_upwards [closed_vacuum p P hDense hGround hTrans w B r hr hw (X * X) ξ e] with l hl
  intro h
  dsimp only
  let G := fun i j => actualCommonCentralRNGram p P (w i) (w j) l
  letI := actualGramFiberNorm G h.1 h.2
  letI := actualGramFiberInner G h.1 h.2
  letI := actualGramFiber_complete G h.1 h.2
  obtain ⟨h0,hR⟩ := hl h
  refine ⟨h0,?_⟩
  intro R cont basis mul hm J N cut heatOne rank Ω hΩ
  have hh := originalRNReadEq_mul851 B R mul hm cut heatOne
  exact (scalar_heat_square N _ h0 rank Ω hΩ).symm.trans
    (hR R cont basis _ (originalRNReadEq_mul851 B R mul hm hh hh))

#print axioms XuGap.NativeSchwartz.read_square
end XuGap.NativeSchwartz
