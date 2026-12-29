import XuGap.ActualCommonRNSpectralClosureRead
import XuGap.ActualCommonRNPrimitiveLinear
import XuGap.OriginalRNClosureReadOps851

/-! Pass an identity on the original vacuum to every continuous
representation of the same countable roster on a common conull set.
The single operator is fixed before taking the null set. -/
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
theorem closed_vacuum (X : H →L[ℂ] H) (ξ : ℂ) (e : X F.vacuum = ξ • (F.vacuum : H)) :
    ∀ᵐ l ∂actualCommonCenterMeasure p P, ∀ h : ActualRNGramGood p P w l,
      let G := fun i j => actualCommonCentralRNGram p P (w i) (w j) l
      letI := actualGramFiberNorm G h.1 h.2
      letI := actualGramFiberInner G h.1 h.2
      let v := actualGramFiberBasis G h.1 h.2
      ⟪v 0,v 0⟫_ℂ = 1 ∧
      ∀ R : closure (range B) → actualGramFiber G h.1 h.2 →L[ℂ] actualGramFiber G h.1 h.2,
        Continuous R →
        (∀ n i, R ⟨B n,subset_closure (mem_range_self n)⟩ (v i) = v (r n i)) →
        ∀ Y, OriginalRNReadEq851 B R X Y → ⟪v 0,Y (v 0)⟫_ℂ = ξ := by
  have unit := actualCommonRNGram_vacuum_normalized p P hDense hGround hTrans
  by_cases hx : X ∈ closure (range B)
  · filter_upwards [unit, actualRNGram_smul_right_ae p P hDense hGround hTrans
      F.vacuum F.vacuum ξ, actualRNClosureRead_ae p P hDense hGround hTrans w B r hr ⟨X,hx⟩]
      with l h0 hmul hread
    intro h
    dsimp only
    let G := fun i j => actualCommonCentralRNGram p P (w i) (w j) l
    letI := actualGramFiberNorm G h.1 h.2
    letI := actualGramFiberInner G h.1 h.2
    constructor
    · rw [actualGramFiberBasis_read,hw,h0]
    intro R hR basis Y hY
    obtain ⟨_,rfl⟩ := hY
    have he := hread h R hR basis 0 0
    change _ = actualCommonCentralRNGram p P (w 0) (X (w 0)) l at he
    change actualCommonCentralRNGram p P (F.vacuum:H) (ξ • (F.vacuum:H)) l =
        ξ * actualCommonCentralRNGram p P (F.vacuum:H) F.vacuum l at hmul
    rw [hw,e,hmul,h0,mul_one] at he
    exact he
  · filter_upwards [unit] with l h0
    intro h
    dsimp only
    let G := fun i j => actualCommonCentralRNGram p P (w i) (w j) l
    letI := actualGramFiberNorm G h.1 h.2
    letI := actualGramFiberInner G h.1 h.2
    constructor
    · rw [actualGramFiberBasis_read,hw,h0]
    exact fun _ _ _ _ hY => False.elim (hx hY.choose)

#print axioms XuGap.NativeSchwartz.closed_vacuum
end XuGap.NativeSchwartz
