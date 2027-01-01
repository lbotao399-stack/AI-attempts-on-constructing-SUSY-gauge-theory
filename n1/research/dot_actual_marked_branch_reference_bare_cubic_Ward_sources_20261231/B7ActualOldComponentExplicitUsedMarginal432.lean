import ActualOldCompleteUsedGaussianDensity432

/-! Actual old component marginal on BOTH raw link inputs
and explicit Z operands, as required by original (11.2),
(12.4)--(12.7). One full covariance and one marginal.
No assertion that a raw-only set contains the ratio endpoints. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open Matrix MeasureTheory
noncomputable section
variable {n : ℕ} [NeZero n]
variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R]

def actualOldComponentCoordinates432
    (w : Windows I (Link n × Fin 3))
    (Sraw : Finset (Link n)) (Zreads : Finset I) : Finset I :=
  actualOldUsedCoordinates432 w Sraw ∪ Zreads

theorem actualOldComponent_raw_mem432
    (w : Windows I (Link n × Fin 3))
    (Sraw : Finset (Link n)) (Zreads : Finset I)
    (i : I) (h : (w.loc i).1 ∈ Sraw) :
    i ∈ actualOldComponentCoordinates432 w Sraw Zreads :=
  Finset.mem_union_left _ ((actualOldUsedCoordinates_mem432 w Sraw i).mpr h)

theorem actualOldComponent_Z_mem432
    (w : Windows I (Link n × Fin 3))
    (Sraw : Finset (Link n)) (Zreads : Finset I)
    (i : I) (h : i ∈ Zreads) :
    i ∈ actualOldComponentCoordinates432 w Sraw Zreads :=
  Finset.mem_union_right _ h

theorem actualOldComponentRawAgreement432
    (w : Windows I (Link n × Fin 3)) (A : Rows (Link n × Fin 3) R)
    (g : ℝ) (Ubar UF : Config n) (frozen : Link n → Bool)
    (Sraw : Finset (Link n)) (Zreads : Finset I)
    (z : actualOldComponentCoordinates432 w Sraw Zreads → ℝ)
    (u v : I → ℝ) (e : Link n) (he : e ∈ Sraw) :
    actualHeldNativeField w A g Ubar UF frozen
        (actualHeldCompletion (actualOldComponentCoordinates432 w Sraw Zreads) z u) e =
      actualHeldNativeField w A g Ubar UF frozen
        (actualHeldCompletion (actualOldComponentCoordinates432 w Sraw Zreads) z v) e := by
  apply actualHeldNativeField_used
  intro i hi
  apply actualOldComponent_raw_mem432 w Sraw Zreads i
  rw [hi]
  exact he

/-- The actual full conditional centered Gaussian on real coordinates,
with the physical g=y^(-1/2), is integrated once over the complement
of the union. β may be complex with positive real part. -/
theorem actualOldComponentGaussianDensity432
    (w : Windows I (Link n × Fin 3)) (A : Rows (Link n × Fin 3) R)
    (Sraw : Finset (Link n)) (Zreads : Finset I)
    (y : ℝ) (hy : 0 < y) (β : ℂ) (hβ : 0 < β.re)
    (hCov : (w.cov A).PosDef)
    (z : actualOldComponentCoordinates432 w Sraw Zreads → ℝ) :
    let used := actualOldComponentCoordinates432 w Sraw Zreads
    (∫ u : {i : I // i ∉ used} → ℝ,
      actualComplexDensity (y⁻¹ • (w.cov A)⁻¹) β
        (Sum.elim z u ∘ (actualUsedUnusedEquiv used).symm)) =
      actualComplexDensity (actualHeldLocalPrecision w A used y) β z := by
  intro used
  simp_rw [actualOldDensityScale432]
  unfold actualHeldLocalPrecision
  rw [actualOldDensityScale432]
  have hb : 0 < (β * (y⁻¹ : ℝ)).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_pos hβ (inv_pos.2 hy)
  exact actualUsedMarginalFromFullWindows w A used hCov _ hb z

/-- A complete registered single original component coefficient
(evaluated at the common union z) factors out of this one marginal. -/
theorem actualOldComponentGaussianFactor432
    (w : Windows I (Link n × Fin 3)) (A : Rows (Link n × Fin 3) R)
    (Sraw : Finset (Link n)) (Zreads : Finset I)
    (y : ℝ) (hy : 0 < y) (β : ℂ) (hβ : 0 < β.re)
    (hCov : (w.cov A).PosDef)
    (z : actualOldComponentCoordinates432 w Sraw Zreads → ℝ)
    (F : (actualOldComponentCoordinates432 w Sraw Zreads → ℝ) → ℂ) :
    let used := actualOldComponentCoordinates432 w Sraw Zreads
    (∫ u : {i : I // i ∉ used} → ℝ, F z *
      actualComplexDensity (y⁻¹ • (w.cov A)⁻¹) β
        (Sum.elim z u ∘ (actualUsedUnusedEquiv used).symm)) =
      F z * actualComplexDensity (actualHeldLocalPrecision w A used y) β z := by
  intro used
  rw [integral_const_mul, actualOldComponentGaussianDensity432
      w A Sraw Zreads y hy β hβ hCov z]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldComponentRawAgreement432
#print axioms Step17Source.Occupied.Marked.actualOldComponentGaussianDensity432
#print axioms Step17Source.Occupied.Marked.actualOldComponentGaussianFactor432
