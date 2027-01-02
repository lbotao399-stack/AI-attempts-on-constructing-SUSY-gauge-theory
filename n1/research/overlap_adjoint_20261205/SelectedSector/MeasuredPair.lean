import SelectedSector.SlabPair
import SelectedSector.TwoPoint

/-! The empty-word reading determines the common chiral scalar.
The anchor inequality for four points is reserved for the central
square, where one needs control of the variance as well. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {ξ ξP : ℂ} {P : Periodic A ξ ξP}
variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ} {Q bar : Fin 2 → Module.End ℂ W} {s : W}
    {I : Labels b q bar} {X : Sites} {a : OriginalRealCompactTest} {g : G}


variable (C : Common S F Λ) (B : Tags F Q bar)

include C in
omit [AddCommGroup W] [Module ℂ W] in
theorem Chiral.measured {i : Bool × W} (hc : Chiral F i)
    (ha : (∫ x, a.val x) = 1)
    (he : ⟪(F.vacuum:H),S.cut 0 (ordered F i a a) - ξ • (F.vacuum:H)⟫_ℂ = 0) :
    PairValue F i ξ := by
  intro f g hf hg
  have h := (hc.square C.generator C.ground C.move a f g ha hf hg).trans
    (hc.square C.generator C.ground C.move a a a ha ha ha).symm
  rw [inner_sub_right,sub_eq_zero,inner_smul_right,inner_self_eq_norm_sq_to_K,F.normalized] at he
  rw [← C.ground,(S.cut_band 0).hermitian,h,he]
  simp

include C B in
theorem Correlations.measured (u : Correlations F s I P g X)
    (h : ∀ j, bar j s = 0) (ha : (∫ x, a.val x) = 1) : PairValue F (false,s) ξ :=
  (B.chiral s h).measured (C:=C) ha (u.empty (C:=C) B h ha)

#print axioms XuGap.SelectedSector.Chiral.measured
#print axioms XuGap.SelectedSector.Correlations.measured
end XuGap.SelectedSector
