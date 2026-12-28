import XuGap.LaboratoryRay

/-!
# Two component tests of the displacement field

Both sites remain distinct throughout the expansion. The current
and the selected point in the angular expansion are fixed when the
dotted argument varies.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
variable {Ω A B I : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {D : AngularExpansion Ω A B} {P : Separated I V} {S : DottedSpin V WeylPair}
    {K : UnitGradient D S P (H →L[ℂ] H)} {L : FinitePart}
    {x : Spatial} {s one b : V} {u z y : WeylPair} {v : ℂ} {w : Momentum}
    {E W I' : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]

theorem spinUnit_expansion (u : WeylPair) :
    u 0 • spinUnit 0 + u 1 • spinUnit 1 = u := by
  ext i
  fin_cases i <;> simp [spinUnit,Pi.single_apply]

omit [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] in
theorem UnitGradient.two_columns {n : ℕ} (hx : x ≠ 0)
    (h : ∀ j, WilsonAlong J n (K.ray (spinUnit j))
      (C.logN x s (F.oneForm (spaceVector x) (spinUnit j)))) (r : WeylPair) :
    WilsonAlong J n (K.ray r) (C.logN x s (F.oneForm (spaceVector x) r)) := by
  intro c hc t ht
  have k (j : Fin 2) := h j c hc t ht
  have g := two_sites (Real.exp_pos (-t)) hx
  rw [K.hlin r t ht]
  simp only [K.hlin _ t ht,MultipletChart.logN,C.lineN_eq g] at k
  conv_lhs => rw [← spinUnit_expansion r]
  conv_rhs => rw [← spinUnit_expansion r]
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,k,MultipletChart.logN,
    C.lineN_eq g,LinearMap.add_apply,LinearMap.smul_apply]
  module

theorem spaceVector_half (hw : w 0 = 0) :
    spaceVector ((1/2:ℝ) • spatialPart w) = (1/2:ℝ) • w := by
  rw [map_smul]
  congr 1
  ext i
  cases i using Fin.cases
  · exact hw.symm
  · rfl

theorem spatialPart_half_ne_zero (hw : w 0 = 0) (h : ‖w‖ = 1) :
    (1/2:ℝ) • spatialPart w ≠ 0 := by
  intro e
  have t := spaceVector_half hw
  rw [e,map_zero] at t
  exact smul_ne_zero (by norm_num : (1/2:ℝ) ≠ 0)
    (norm_pos_iff.mp (h.symm ▸ zero_lt_one : 0 < ‖w‖)) t.symm

#print axioms XuGap.spinUnit_expansion
#print axioms XuGap.UnitGradient.two_columns
#print axioms XuGap.spaceVector_half
#print axioms XuGap.spatialPart_half_ne_zero

end XuGap
