import HiddenLinks

/-! # The actual vacuum factor on the doubled gauge lattice

Step 03 uses the opposite cut and the massless gluino. Extend the
unweighted factor by zero off the closed regular set. This extension
does not change the physical density, including at zeros of the weight.
-/

set_option autoImplicit false
noncomputable section
namespace Paper.Occupied
open ConnectedCutoff MeasureTheory
open scoped ComplexOrder

variable {N : ℕ+} {U V : GaugeField (N*2)} {c : SU2 → ℝ}

def hiddenVacuum (U : GaugeField (N*2)) : ℝ :=
  ‖{W : GaugeField (N*2) | Regular (fermionLinks W)}.indicator
    (fun W => gluinoIntegral (opposite N) (fermionLinks W) 0 0) U‖

theorem hiddenVacuum_nonneg (U : GaugeField (N*2)) : 0 ≤ hiddenVacuum U :=
  norm_nonneg _

theorem hiddenVacuum_eq (h : Regular (fermionLinks U)) :
    hiddenVacuum U = ‖gluinoIntegral (opposite N) (fermionLinks U) 0 0‖ := by
  rw [hiddenVacuum, Set.indicator_of_mem
    (show U ∈ {W | Regular (fermionLinks W)} from h)]

theorem hiddenVacuum_congr
    (h : ∀ e, e ∉ Set.range (hiddenLink (N:=N)) → U e = V e) :
    hiddenVacuum U = hiddenVacuum V := by
  classical
  simp only [hiddenVacuum, Set.indicator, Set.mem_setOf_eq, hidden_fermionLinks h]

theorem hiddenVacuum_continuousOn (N : ℕ+) :
    ContinuousOn (hiddenVacuum (N:=N)) {U | Regular (fermionLinks U)} := by
  have hc : ContinuousOn (fun U : GaugeField (N*2) =>
      gluinoIntegral (opposite N) (fermionLinks U) 0 0) {U | Regular (fermionLinks U)} :=
    (integral_continuous (opposite N) 0 0).comp links_continuous.continuousOn fun _ h => h
  exact hc.norm.congr fun _ h => hiddenVacuum_eq h

theorem hiddenVacuum_bounded (N : ℕ+) :
    Measurable (hiddenVacuum (N:=N)) ∧ ∃ C, ∀ U : GaugeField (N*2), ‖hiddenVacuum U‖ ≤ C := by
  have hc : ContinuousOn (fun U : GaugeField (N*2) =>
      gluinoIntegral (opposite N) (fermionLinks U) 0 0) {U | Regular (fermionLinks U)} :=
    (integral_continuous (opposite N) 0 0).comp links_continuous.continuousOn fun _ h => h
  obtain ⟨hm,C,hC⟩ := mask_measurable hc
  exact ⟨hm.norm,C,fun U => by rw [Real.norm_of_nonneg (hiddenVacuum_nonneg U)]; exact hC U⟩

theorem hiddenVacuum_integrable (N : ℕ+) :
    Integrable (hiddenVacuum (N:=N)) (gaugeMeasure (N*2)) := by
  obtain ⟨hm,C,hC⟩ := hiddenVacuum_bounded N
  exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hC)

theorem hiddenVacuum_mul_integrable {μ : Measure (GaugeField (N*2))}
    {f : GaugeField (N*2) → ℝ} (hf : Integrable f μ) :
    Integrable (fun U => f U * hiddenVacuum U) μ := by
  obtain ⟨hm,C,hC⟩ := hiddenVacuum_bounded N
  exact hf.mul_bdd (c:=C) hm.aestronglyMeasurable (ae_of_all _ hC)

theorem hiddenVacuum_weight_integrable (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    Integrable (fun U : GaugeField (N*2) => wilsonWeight β c U * hiddenVacuum U)
      (gaugeMeasure (N*2)) :=
  hiddenVacuum_mul_integrable ((wilsonFamily N β hc).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

/-- Orientation is fixed by the same Berezin integral as in Step 03. -/
theorem hiddenVacuum_berezin (h : Regular (fermionLinks U)) :
    berezin (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U))) =
      (hiddenVacuum U : ℂ) * massIntegral N := by
  have e := gluino_berezin (opposite N) (fermionLinks U) h 0
  rw [massless] at e
  rw [e,hiddenVacuum_eq h]
  exact congrArg (fun z : ℂ => z * massIntegral N)
    (Complex.eq_coe_norm_of_nonneg (gluino_nonneg (opposite N) _ h))

theorem hiddenVacuum_reading_of_regular (β : ℝ) (U : GaugeField (N*2))
    (h : wilsonWeight β c U ≠ 0 → Regular (fermionLinks U)) :
    reading (N:=N) β c (fun _ => 1) U =
      ((wilsonWeight β c U * hiddenVacuum U : ℝ) : ℂ) * massIntegral N := by
  by_cases hz : wilsonWeight β c U = 0
  · simp [reading,hz]
  · simp only [reading,mul_one,hiddenVacuum_berezin (h hz),Complex.ofReal_mul,mul_assoc]

theorem hiddenVacuum_reading (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2)) :
    reading (N:=N) β c (fun _ => 1) U =
      ((wilsonWeight β c U * hiddenVacuum U : ℝ) : ℂ) * massIntegral N :=
  hiddenVacuum_reading_of_regular β U ((wilsonFamily N β hc).regular U)

/-- The identity also holds after restriction to an arbitrary event. -/
theorem hiddenVacuum_setIntegral (β : ℝ) (hc : IsCutoff c) (s : Set (GaugeField (N*2))) :
    (∫ U in s, reading (N:=N) β c (fun _ => 1) U ∂gaugeMeasure (N*2)) =
      ((∫ U in s, wilsonWeight β c U * hiddenVacuum U ∂gaugeMeasure (N*2) : ℝ) : ℂ) *
        massIntegral N := by
  rw [← integral_complex_ofReal,← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ (hiddenVacuum_reading β hc))

theorem hiddenVacuum_partition (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    latticeIntegral (N:=N) β c (fun _ => 1) =
      ((∫ U, wilsonWeight β c U * hiddenVacuum (N:=N) U ∂gaugeMeasure (N*2) : ℝ) : ℂ) *
        massIntegral N := by
  have h := hiddenVacuum_setIntegral (N:=N) β hc Set.univ
  rw [setIntegral_univ,setIntegral_univ] at h
  exact h

theorem hiddenVacuum_partition_pos (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    0 < ∫ U, wilsonWeight β c U * hiddenVacuum (N:=N) U ∂gaugeMeasure (N*2) := by
  have h := ((step03 (N:=N)).2.2.1 β c hc).2.1
  rw [hiddenVacuum_partition N β hc,mul_div_assoc,div_self mass_ne,mul_one] at h
  exact (Complex.lt_def.mp h).1

section Insertions
variable (cut : Lattice N) (O : GaugeField (N*2) → Grassmann N)

/-- Unweighted Berezin insertion, with the same zero extension as the vacuum. -/
def hiddenInsertion (U : GaugeField (N*2)) : ℂ :=
  {W : GaugeField (N*2) | Regular (fermionLinks W)}.indicator
    (fun W => berezin (gaussian (pairForm cut W) * O W)) U

theorem hiddenInsertion_congr
    (h : ∀ e, e ∉ Set.range (hiddenLink (N:=N)) → U e = V e) (hO : O U = O V) :
    hiddenInsertion cut O U = hiddenInsertion cut O V := by
  classical
  simp only [hiddenInsertion,Set.indicator,Set.mem_setOf_eq,pairForm,hidden_fermionLinks h,hO]

theorem hiddenInsertion_integrable (hO : Tame O) :
    Integrable (hiddenInsertion cut O) (gaugeMeasure (N*2)) := by
  let s := {U : GaugeField (N*2) | Regular (fermionLinks U)}
  have hs : MeasurableSet s := (regular_closed.preimage links_continuous).measurableSet
  obtain ⟨a,C,b⟩ := ((tame_gaussian (masked_entry (form_continuous cut))).mul hO) berezinOn
  have hi := (Integrable.of_bound (μ:=gaugeMeasure (N*2)) a.aestronglyMeasurable C
    (ae_of_all _ b)).indicator hs
  refine hi.congr (ae_of_all _ fun W => ?_)
  change s.indicator (fun U => berezin (gaussian (masked (pairForm cut) U) * O U)) W =
    s.indicator (fun U => berezin (gaussian (pairForm cut U) * O U)) W
  by_cases hW : W ∈ s
  · simp only [Set.indicator_of_mem hW,masked_eq (pairForm cut) (U:=W) hW]
  · rw [Set.indicator_of_notMem hW,Set.indicator_of_notMem hW]

theorem hiddenInsertion_reading (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2)) :
    reading β c O U = (wilsonWeight β c U : ℂ) * hiddenInsertion (opposite N) O U := by
  by_cases h : wilsonWeight β c U = 0
  · simp [reading,h]
  · have hr : U ∈ {W | Regular (fermionLinks W)} := (wilsonFamily N β hc).regular U h
    simp only [hiddenInsertion,Set.indicator_of_mem hr,reading,pairForm]

theorem hiddenInsertion_latticeIntegral (β : ℝ) (hc : IsCutoff c) :
    latticeIntegral β c O = ∫ U, (wilsonWeight β c U : ℂ) * hiddenInsertion (opposite N) O U
      ∂gaugeMeasure (N*2) :=
  integral_congr_ae (ae_of_all _ (hiddenInsertion_reading O β hc))

theorem hiddenInsertion_column {k : ℕ} (x : Fin k → Lattice N) (l : Fin k → Field)
    (Z : Matrix Field Field ℂ)
    (h : ∀ e, e ∉ Set.range (hiddenLink (N:=N)) → U e = V e) :
    hiddenInsertion cut (column x l Z) U = hiddenInsertion cut (column x l Z) V :=
  hiddenInsertion_congr cut _ h (hidden_column h x l Z)

theorem hiddenInsertion_column_integrable {k : ℕ} (x : Fin k → Lattice N) (l : Fin k → Field)
    (Z : Matrix Field Field ℂ) :
    Integrable (hiddenInsertion cut (column x l Z)) (gaugeMeasure (N*2)) :=
  hiddenInsertion_integrable cut _ (column_tame x l Z)

end Insertions
end Paper.Occupied
end
