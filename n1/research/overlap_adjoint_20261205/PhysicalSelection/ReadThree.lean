import XuGap.OriginalRNReadMultiplierNorm851
import XuGap.ActualCommonRNSpectralClosureData

/-! A bounded three-term equality is preserved by the actual central
read. In particular the two outside factors need not be projections. -/
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace ComplexConjugate CompactlySupported
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 3300000
set_option maxRecDepth 4800
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {S : JointSpectrum H} {B : ℕ → H →L[ℂ] H} {v : ℕ → K} {r : ℕ → ℕ → ℕ}
    {hMem : ∀ f : C_c(FourMomentum,ℝ), S.read (actualCompactRealSymbol f) ∈ closure (range B)}
    (C : ActualRNClosureSpectrum S B v r hMem)

theorem read_sandwich {U M V : H →L[ℂ] H} {U' M' V' : K →L[ℂ] K}
    (hu : OriginalRNReadEq851 B C.R U U') (hm : OriginalRNReadEq851 B C.R M M')
    (hv : OriginalRNReadEq851 B C.R V V') :
    OriginalRNReadEq851 B C.R (star U * M * V) (star U' * M' * V') :=
  originalRNReadEq_mul851 B C.R C.mulClosed C.mulLaw
    (originalRNReadEq_mul851 B C.R C.mulClosed C.mulLaw
      (originalRNReadEq_star851 B C.R C.starClosed C.starLaw hu) hm) hv

theorem read_three {U V X Y M N : H →L[ℂ] H} {U' V' X' Y' M' N' : K →L[ℂ] K} (z : ℂ)
    (hu : OriginalRNReadEq851 B C.R U U') (hv : OriginalRNReadEq851 B C.R V V')
    (hx : OriginalRNReadEq851 B C.R X X') (hy : OriginalRNReadEq851 B C.R Y Y')
    (hm : OriginalRNReadEq851 B C.R M M') (hn : OriginalRNReadEq851 B C.R N N')
    (h : ∀ a b, ⟪U a,N (V b)⟫_ℂ = ⟪X a,M (V b)⟫_ℂ - z * ⟪U a,M (Y b)⟫_ℂ) :
    ∀ a b, ⟪U' a,N' (V' b)⟫_ℂ = ⟪X' a,M' (V' b)⟫_ℂ - z * ⟪U' a,M' (Y' b)⟫_ℂ := by
  have e : star U * N * V = star X * M * V - z • (star U * M * Y) := by
    apply ContinuousLinearMap.ext
    intro b
    apply ext_inner_left ℂ
    intro a
    simpa only [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,inner_sub_right,
      inner_smul_right,ContinuousLinearMap.adjoint_inner_right] using h a b
  have first := read_sandwich C hu hn hv
  have last := originalRNReadEq_sub851 B C.R C.addClosed C.smulClosed C.addLaw C.smulLaw
    (read_sandwich C hx hm hv)
    (originalRNReadEq_smul851 B C.R C.smulClosed C.smulLaw (read_sandwich C hu hm hy) z)
  rw [e] at first
  obtain ⟨_,h₁⟩ := first
  obtain ⟨_,h₂⟩ := last
  intro a b
  simpa only [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,inner_sub_right,
    inner_smul_right,ContinuousLinearMap.adjoint_inner_right] using
      congrArg (fun L : K →L[ℂ] K => ⟪a,L b⟫_ℂ) (h₁.symm.trans h₂)

#print axioms XuGap.NativeSchwartz.read_sandwich
#print axioms XuGap.NativeSchwartz.read_three
end XuGap.NativeSchwartz
