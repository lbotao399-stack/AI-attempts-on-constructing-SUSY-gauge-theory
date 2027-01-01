import ActualOrderedWordBinding

/-! Actual fine-law integral and common normalization of the original
ordered raw and centered two-slot coefficients. The older one-lattice
gaugeDensity is used only as the verified nonzero-support condition; it
never replaces the physical fine wilsonWeight or gaugeMeasure. -/
namespace Step17Source.Occupied.Orientation
noncomputable section
open Matrix Complex MeasureTheory
open scoped BigOperators
open Step17Source.Occupied.Reindex Step17Source.Bilinear
open Step17Source.Occupied.Exact
open XuGap.ActualFiniteSU2OverlapU01 (fieldWord vacuum masslessTuning)
variable (N : ℕ+)

def linkedRead {k : ℕ} (U : Paper.GaugeField (N*2)) (f : Fin k → SourceSlot N → ℂ) : ℂ :=
  fieldWord (linkedConfig N U) masslessTuning k f

def linkedVacuumRead (U : Paper.GaugeField (N*2)) : ℂ :=
  vacuum (linkedConfig N U) masslessTuning

def linkedRawIntegral {k : ℕ} (β : ℝ) (c : Paper.SU2 → ℝ)
    (f : Paper.GaugeField (N*2) → Fin k → SourceSlot N → ℂ) : ℂ :=
  ∫ U, (Paper.wilsonWeight β c U : ℂ) * linkedRead N U (f U) ∂Paper.gaugeMeasure (N*2)

def linkedVacuumIntegral (β : ℝ) (c : Paper.SU2 → ℝ) : ℂ :=
  ∫ U, (Paper.wilsonWeight β c U : ℂ) * linkedVacuumRead N U ∂Paper.gaugeMeasure (N*2)

theorem linked_raw_integral (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    {k : ℕ} (f : Paper.GaugeField (N*2) → Fin k → SourceSlot N → ℂ) :
    originalIntegral β c (fun U => ExteriorAlgebra.ιMulti ℂ k (targetRows N (f U))) =
      orientationSign N * linkedRawIntegral N β c f := by
  unfold originalIntegral linkedRawIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  by_cases h : Paper.wilsonWeight β c U = 0
  · simp [h]
  · change (Paper.wilsonWeight β c U:ℂ) * Paper.berezin
      (Paper.gaussian (originalKernel U) * ExteriorAlgebra.ιMulti ℂ k (targetRows N (f U))) =
      orientationSign N * ((Paper.wilsonWeight β c U : ℂ) * linkedRead N U (f U))
    rw [actual_raw_word N β hc U h,linkedRead]
    ring

theorem linked_vacuum_integral (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c) :
    originalIntegral (N:=N) β c (fun _ => 1) = orientationSign N * linkedVacuumIntegral N β c := by
  unfold originalIntegral linkedVacuumIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  by_cases h : Paper.wilsonWeight β c U = 0
  · simp [h]
  · change (Paper.wilsonWeight β c U:ℂ) * Paper.berezin
      (Paper.gaussian (originalKernel U) * 1) =
      orientationSign N * ((Paper.wilsonWeight β c U : ℂ) * linkedVacuumRead N U)
    rw [mul_one,actual_raw_vacuum N β hc U h,linkedVacuumRead]
    ring

theorem linked_vacuum_ne (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c) :
    linkedVacuumIntegral N β c ≠ 0 := by
  have h := (actualAdmittedVacua (N:=N) β hc).2.2
  rw [linked_vacuum_integral N β hc] at h
  exact right_ne_zero_of_mul h

/-- A single common, nonvanishing integrated denominator on the actual
physical fine law; fixed sign cancels for every separately ordered word. -/
theorem linked_raw_normalized (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    {k : ℕ} (f : Paper.GaugeField (N*2) → Fin k → SourceSlot N → ℂ) :
    originalIntegral β c (fun U => ExteriorAlgebra.ιMulti ℂ k (targetRows N (f U))) /
      originalIntegral (N:=N) β c (fun _ => 1) =
      linkedRawIntegral N β c f / linkedVacuumIntegral N β c := by
  rw [linked_raw_integral N β hc,linked_vacuum_integral N β hc,
    mul_div_mul_left _ _ (orientationSign_ne N)]

/-- The actual target λ_t=iλ_o phase on arbitrary ordered raw rows, with
the literal exponent k rather than an adjusted occupied reference phase. -/
theorem phaseMap_ordered {k : ℕ} (f : Fin k → Paper.Component N → ℂ) :
    phaseMap N (ExteriorAlgebra.ιMulti ℂ k f) =
      Complex.I^k • ExteriorAlgebra.ιMulti ℂ k f := by
  unfold phaseMap
  rw [ExteriorAlgebra.map_apply_ιMulti]
  change (ExteriorAlgebra.ιMulti ℂ k) (fun j => Complex.I • f j) = _
  rw [AlternatingMap.map_smul_univ]
  simp

theorem shifted_raw_integral (β : ℝ) (c : Paper.SU2 → ℝ)
    {k : ℕ} (f : Paper.GaugeField (N*2) → Fin k → SourceSlot N → ℂ) :
    originalIntegral β c (fun U => phaseMap N (ExteriorAlgebra.ιMulti ℂ k (targetRows N (f U)))) =
      Complex.I^k * originalIntegral β c (fun U => ExteriorAlgebra.ιMulti ℂ k (targetRows N (f U))) := by
  unfold originalIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  change (Paper.wilsonWeight β c U:ℂ) * Paper.berezin
    (Paper.gaussian (originalKernel U) * phaseMap N (ExteriorAlgebra.ιMulti ℂ k (targetRows N (f U)))) =
    Complex.I^k * ((Paper.wilsonWeight β c U:ℂ) * Paper.berezin
      (Paper.gaussian (originalKernel U) * ExteriorAlgebra.ιMulti ℂ k (targetRows N (f U))))
  rw [phaseMap_ordered,mul_smul_comm,map_smul]
  simp only [smul_eq_mul]
  ring

theorem literal_raw_normalized (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    {k : ℕ} (f : Paper.GaugeField (N*2) → Fin k → SourceSlot N → ℂ) :
    Paper.expectation β c (fun U => ExteriorAlgebra.ιMulti ℂ k (targetRows N (f U))) =
      Complex.I^k * (linkedRawIntegral N β c f / linkedVacuumIntegral N β c) := by
  rw [expectation_phaseMap,shifted_raw_integral,mul_div_assoc,linked_raw_normalized N β hc]

/-- Original order (p,q); the local contact is reversed (q,p) by definition. -/
def linkedPairRows (p q : Paper.Component N) : Fin 2 → SourceSlot N → ℂ :=
  ![Pi.single ((slotEquiv N (targetCut N)).symm p) 1,
    Pi.single ((slotEquiv N (targetCut N)).symm q) 1]

theorem target_pair_rows (p q : Paper.Component N) :
    ExteriorAlgebra.ιMulti ℂ 2 (targetRows N (linkedPairRows N p q)) = Paper.gluino p * Paper.gluino q := by
  have e : targetRows N (linkedPairRows N p q) =
    ![(Pi.single p (1:ℂ) : Paper.Component N→ℂ), Pi.single q 1] := by
    funext i r
    fin_cases i <;> simp [targetRows,linkedPairRows,Pi.single_apply,(slotEquiv N (targetCut N)).symm.injective.eq_iff]
  rw [e,ExteriorAlgebra.ιMulti_apply]
  simp [Paper.gluino,List.ofFn_succ]

theorem contact_reindex (p q : Paper.Component N) :
    pairContact p q = XuGap.ActualFiniteSU2OverlapU01.charge
      ((slotEquiv N (targetCut N)).symm q) ((slotEquiv N (targetCut N)).symm p) := by
  unfold pairContact
  rw [← charge_equal N (targetCut N)]
  have e := reindex_entry N (targetCut N)
    (XuGap.ActualFiniteSU2OverlapU01.charge (n:=N.val))
    ((slotEquiv N (targetCut N)).symm q) ((slotEquiv N (targetCut N)).symm p)
  simpa only [Equiv.apply_symm_apply] using e

def linkedCenteredPairRead (U : Paper.GaugeField (N*2)) (p q : Paper.Component N) : ℂ :=
  linkedRead N U (linkedPairRows N p q) + pairContact p q * linkedVacuumRead N U

/-- Close the actual local two-slot contact at the coefficient level,
including zero-mode fibers and repeated slot labels. -/
theorem actual_centered_pair (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U ≠ 0) (p q : Paper.Component N) :
    Paper.berezin (Paper.gaussian (originalKernel U) * pairWithContact p q) =
      orientationSign N * linkedCenteredPairRead N U p q := by
  unfold pairWithContact linkedCenteredPairRead linkedRead linkedVacuumRead
  rw [mul_add,map_add,mul_smul_comm,mul_one,map_smul,← target_pair_rows N p q,
    actual_raw_word N β hc U hw,actual_raw_vacuum N β hc U hw]
  simp only [smul_eq_mul]
  ring

def linkedCenteredBilinearRead (U : Paper.GaugeField (N*2)) (x : Paper.Lattice N) (u : Bool) : ℂ :=
  ∑ a, ∑ b, ∑ color : Fin 3, (originalCharge * chiralProjector u) a b *
    linkedCenteredPairRead N U (x,a,color) (x,b,color)

theorem actual_centered_bilinear (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U ≠ 0) (x : Paper.Lattice N) (u : Bool) :
    Paper.berezin (Paper.gaussian (originalKernel U) * originalCenteredBilinear x u) =
      orientationSign N * linkedCenteredBilinearRead N U x u := by
  rw [originalCenteredBilinear_pair]
  unfold linkedCenteredBilinearRead
  simp only [Finset.mul_sum,map_sum,mul_smul_comm,map_smul,actual_centered_pair N β hc U hw,smul_eq_mul]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro col _
  ring

def linkedBilinearIntegral (β : ℝ) (c : Paper.SU2 → ℝ) (x : Paper.Lattice N) (u : Bool) : ℂ :=
  ∫ U, (Paper.wilsonWeight β c U : ℂ) * linkedCenteredBilinearRead N U x u ∂Paper.gaugeMeasure (N*2)

theorem linked_bilinear_integral (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (x : Paper.Lattice N) (u : Bool) :
    originalIntegral β c (fun _ => originalCenteredBilinear x u) =
      orientationSign N * linkedBilinearIntegral N β c x u := by
  unfold originalIntegral linkedBilinearIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  by_cases h : Paper.wilsonWeight β c U=0
  · simp [h]
  · change (Paper.wilsonWeight β c U:ℂ) * Paper.berezin
      (Paper.gaussian (originalKernel U) * originalCenteredBilinear x u) =
      orientationSign N * ((Paper.wilsonWeight β c U : ℂ) * linkedCenteredBilinearRead N U x u)
    rw [actual_centered_bilinear N β hc U h]
    ring

/-- Literal Target centered bilinear expectation on the same actual fine
history, with exact common sign and auxiliary κ removed only after
integration. -/
theorem literal_bilinear_normalized (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (x : Paper.Lattice N) (u : Bool) :
    Paper.expectation β c (fun U => Paper.latticeField x U (.bilinear u)) =
      linkedBilinearIntegral N β c x u / linkedVacuumIntegral N β c := by
  rw [← actualOwnerNormalizedTarget β c x u,actualOwnerNormalizedBilinear,
    linked_bilinear_integral N β hc,linked_vacuum_integral N β hc,
    mul_div_mul_left _ _ (orientationSign_ne N)]

/-- Same exact factor κ times sign in the owner auxiliary numerator and
vacuum, not an independent rescaling of either. -/
theorem owner_linked_bilinear (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (x : Paper.Lattice N) (u : Bool) :
    actualOwnerIntegral β c (fun _ => Paper.plainBilinear x u) =
      (auxiliaryScale N * orientationSign N) * linkedBilinearIntegral N β c x u := by
  rw [actualOwnerBilinear,linked_bilinear_integral N β hc,mul_assoc]

theorem owner_linked_vacuum (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c) :
    actualOwnerIntegral (N:=N) β c (fun _ => 1) =
      (auxiliaryScale N * orientationSign N) * linkedVacuumIntegral N β c := by
  rw [actualOwnerVacuum,linked_vacuum_integral N β hc,mul_assoc]

end
end Step17Source.Occupied.Orientation
#print axioms Step17Source.Occupied.Orientation.linked_raw_integral
#print axioms Step17Source.Occupied.Orientation.linked_vacuum_integral
#print axioms Step17Source.Occupied.Orientation.linked_vacuum_ne
#print axioms Step17Source.Occupied.Orientation.linked_raw_normalized
#print axioms Step17Source.Occupied.Orientation.target_pair_rows
#print axioms Step17Source.Occupied.Orientation.contact_reindex
#print axioms Step17Source.Occupied.Orientation.actual_centered_pair
#print axioms Step17Source.Occupied.Orientation.actual_centered_bilinear
#print axioms Step17Source.Occupied.Orientation.linked_bilinear_integral
#print axioms Step17Source.Occupied.Orientation.literal_bilinear_normalized
#print axioms Step17Source.Occupied.Orientation.owner_linked_bilinear
#print axioms Step17Source.Occupied.Orientation.owner_linked_vacuum
#print axioms Step17Source.Occupied.Orientation.phaseMap_ordered
#print axioms Step17Source.Occupied.Orientation.shifted_raw_integral
#print axioms Step17Source.Occupied.Orientation.literal_raw_normalized
