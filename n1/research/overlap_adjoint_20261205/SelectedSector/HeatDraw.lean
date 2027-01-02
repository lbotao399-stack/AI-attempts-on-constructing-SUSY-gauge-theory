import SelectedSector.HeatSeed

/-! Assemble the actual raw fields on the same original Gram carrier.
No selected odd state, smooth word density or separate choice of vacuum. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2400000

open NativeSchwartz
variable {H W L I J Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    [Encodable I] [Encodable J] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ}
variable (D : Heat F L I J) (A : ℕ → H →L[ℂ] H) (X : ℕ → ActualGroundAtom F)

variable [FrechetUrysohnSpace L] (C : Common S F Λ)
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (v : ℕ → Y) (K : D.Closure A v)
    (hRead : ∀ n, OriginalRNReadEq851 (D.full A) K.R
      (S.read (originalRNPhysicalCutFamily851 D.positions n))
      (K.spectrum.read (originalRNPhysicalCutFamily851 D.positions n)))
    (hRank : ∀ y, K.spectrum.cut 0 y = ⟪v 0,y⟫_ℂ • v 0)
    (T : ActualOriginalPoincareFiber (L:=L) K.spectrum) (hPos : T.P = D.P.P) (hMom : T.G = D.P.G)
    (hW : ∀ i, OriginalRNReadEq851 (D.full A) K.R
      (D.P.W (D.g i) : H →L[ℂ] H) (T.W (D.g i) : Y →L[ℂ] Y))
    (hFix : ∀ l y, K.spectrum.cut 0 y = y → T.W l y = y)
    (h0 : ⟪v 0,v 0⟫_ℂ = 1)
local notation "idx" => originalRNPhysicalAllOldIndex851 I 0

include C hRank hPos hMom hW hFix h0 in
theorem Heat.draw
    (hEven : originalRNPhysicalBasisGrade851 D.positions (D.seed A) D.M D.b K F idx
      (D.grade A) (v 0) = v 0)
    (he : Acts X K.spectrum v (fun i f => (originalU06RNFullRegister851
      (originalRNPhysicalBasisActualHeat851 D.positions (D.seed A) D.M D.b K hRead
        F D.smear D.span i) f).act)) :
    Nonempty (Draw D A X v) := by
  have hv : K.spectrum.cut 0 (v 0) = v 0 := by rw [hRank,h0,one_smul]
  let Ω := (K.spectrum.input 0).includeBand (v 0)
  have hΩ : (Ω : Y) = v 0 := hv
  have hn : ‖(Ω : Y)‖ = 1 := by
    have hx := congrArg Complex.re h0
    have hn2 : ‖v 0‖ ^ 2 = 1 := by
      exact (inner_self_eq_norm_sq (𝕜:=ℂ) (v 0)).symm.trans hx
    rw [hΩ]
    nlinarith [norm_nonneg (v 0)]
  have hΓ : originalRNPhysicalBasisGrade851 D.positions (D.seed A) D.M D.b K F idx
      (D.grade A) Ω = Ω := by rw [hΩ,hEven]
  have hw (g : L) : T.W g Ω = Ω := by rw [hΩ]; exact hFix _ _ hv
  have hs := originalRNPhysicalLorentzSequence851 D.P D.g D.dense D.momentum F D.M D.b
    D.smear (fun l i => (i.1,D.a l i.2)) D.label D.push
  let U := fromBasis D.P D.g F (D.seed A) D.M D.b K hRead D.smear D.span D.generators
    (D.member A) idx (D.grade A) C.grade Ω hn hΓ T hPos hMom D.a D.z D.bare
    hW hw (fun l i f _ => hs l i f)
  refine ⟨⟨K,U,⟨?_,hPos,hMom,rfl,rfl,hΩ.symm,?_,hRead,hW,hRank⟩⟩⟩
  · exact fromBasis_links D.P D.g F (D.seed A) D.M D.b K hRead D.smear D.span D.generators
      (D.member A) idx (D.grade A) C.grade Ω hn hΓ T hPos hMom D.a D.z D.bare
      hW hw (fun l i f _ => hs l i f)
  · exact fromBasis_words D.P D.g F (D.seed A) D.M D.b K hRead D.smear D.span D.generators
      (D.member A) idx (D.grade A) C.grade Ω hn hΓ T hPos hMom D.a D.z D.bare
      hW hw (fun l i f _ => hs l i f) X hΩ.symm he

#print axioms XuGap.SelectedSector.Heat.draw
end XuGap.SelectedSector
