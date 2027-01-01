import ActualRelativeReplica

/-! Complete actual supported compact relative source. No physical
history is lost by the cap restriction; outside it the true Wilson
density is identically zero, including irregular fermion configurations.
This is the input to, not a proof of, the subsequent Lie Haar Jacobian. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Classical Matrix Complex MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
variable (N : ℕ+)

def actualRelativeCap : Set (FreeField N) :=
  {Y | ∀ e, Paper.size (Y e)≤21/1000}

theorem actualRelativeCap_measurable : MeasurableSet (actualRelativeCap N) := by
  have hc : Continuous (fun g : Paper.SU2=>Paper.size g) := by
    unfold Paper.size
    exact (continuous_subtype_val.sub continuous_const).norm
  change MeasurableSet {Y : FreeField N | ∀ e, Paper.size (Y e)≤21/1000}
  have he : {Y : FreeField N | ∀ e, Paper.size (Y e)≤21/1000}=
      ⋂ e : FreeIndex N,{Y : FreeField N | Paper.size (Y e)≤21/1000} := by ext Y; simp
  rw [he]
  apply MeasurableSet.iInter
  intro e
  exact measurableSet_le (hc.comp (continuous_apply e)).measurable measurable_const

theorem actual_relative_support (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (V : Paper.GaugeField N) (Y : FreeField N)
    (hw : Paper.wilsonWeight β c (relativeSlice N V Y)≠0) :
    Y∈actualRelativeCap N := by
  intro e
  have hcap : FineCap N (relativeSlice N V Y) (1/1000) :=
    fun x i j hij=>Paper.wilson_small hc hw x i j hij
  have h := actual_relative_chord_cap N V Y (1/1000) (by norm_num) hcap e
  linarith

/-- On physical support, the exact coarse field obeys the enclosing
four-fine-plaquette curvature cap. No assertion that every such coarse
field admits a fine collar completion. -/
theorem actual_coarse_supported_cap (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (V : Paper.GaugeField N) (Y : FreeField N)
    (hw : Paper.wilsonWeight β c (relativeSlice N V Y)≠0)
    (x : Paper.Lattice N) (i j : Fin 4) (hij : i≠j) :
    Paper.size (Paper.plaquette V x i j)≤4/1000 := by
  have h := Paper.loop_size (relativeSlice N V Y)
    (fun y i j h=>Paper.wilson_small hc hw y i j h) x hij
  rw [relativeSlice_coarse] at h
  linarith

/-- The actual cap sits strictly inside the unit chord neighborhood,
uniformly in the lattice volume. This is the actual principal-log
domain condition; it does not establish the SU2 Lie chart Jacobian. -/
theorem actual_relative_strict_unit (Y : FreeField N) (h : Y∈actualRelativeCap N)
    (e : FreeIndex N) : ‖(Y e).val-1‖<1 := by
  change Paper.size (Y e)<1
  exact (h e).trans_lt (by norm_num)

theorem actual_relative_zero_outside (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (V : Paper.GaugeField N) (Y : FreeField N) (h : Y∉actualRelativeCap N) :
    Paper.wilsonWeight β c (relativeSlice N V Y)=0 := by
  by_contra hw
  exact h (actual_relative_support N β hc V Y hw)

/-- Exact zero-boundary extension of the COMPLETE weighted read, on
the same physical positive Wilson cutoff law. -/
theorem actual_relative_weighted_read_cap (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (V : Paper.GaugeField N) (q : Paper.GaugeField (N*2)→ℂ) :
    (∫ F,(Paper.wilsonWeight β c (treeSlice N F V):ℂ)*q (treeSlice N F V) ∂freeMeasure N)=
      ∫ Y in actualRelativeCap N,
        (Paper.wilsonWeight β c (relativeSlice N V Y):ℂ)*q (relativeSlice N V Y) ∂freeMeasure N := by
  let f : FreeField N→ℂ := fun Y=>(Paper.wilsonWeight β c (relativeSlice N V Y):ℂ)*q (relativeSlice N V Y)
  calc
    _ = ∫ Y,f Y ∂freeMeasure N :=
      relativeSlice_read N V (fun U=>(Paper.wilsonWeight β c U:ℂ)*q U)
    _ = ∫ Y,(actualRelativeCap N).indicator f Y ∂freeMeasure N := by
      apply integral_congr_ae
      apply ae_of_all
      intro Y
      by_cases h:Y∈actualRelativeCap N
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]
        unfold f
        rw [actual_relative_zero_outside N β hc V Y h,Complex.ofReal_zero,zero_mul]
    _ = _ := integral_indicator (actualRelativeCap_measurable N)

/-- The full joint unnormalized marked gauge coefficient in the true
supported compact relative coordinates. No separate marker means. -/
theorem actual_relative_jointCoefficient (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (V : Paper.GaugeField N) (l : List (RawPhysicalMark N)) :
    fineGaugeCoefficient N β c (jointGaugeWord N l) V =
      ∫ Y in actualRelativeCap N,(Paper.wilsonWeight β c (relativeSlice N V Y):ℂ)*
        jointGaugeWord N l (relativeSlice N V Y) ∂freeMeasure N := by
  rw [actual_treeSlice_jointCoefficient N β hc]
  exact actual_relative_weighted_read_cap N β hc V (jointGaugeWord N l)

/-- Full actual signed physical integral, including its original
Grassmann/Berezin factor, on the same held coarse variable. -/
theorem actual_relative_integral (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (A : Paper.GaugeField (N*2)→Paper.Grassmann N) (hA : Paper.Tame A)
    (hInv : ∀ T U, A (Paper.gaugeTransform (treeFrame N T) U)=A U) :
    Paper.latticeIntegral β c A=
      ∫ V, ∫ Y in actualRelativeCap N,(Paper.wilsonWeight β c (relativeSlice N V Y):ℂ)*
        Paper.berezin (Paper.gaussian (coarseKernel N V)*A (relativeSlice N V Y))
          ∂freeMeasure N ∂Paper.gaugeMeasure N := by
  rw [actual_treeSlice_integral N β hc A hA hInv]
  congr 1
  funext V
  exact actual_relative_weighted_read_cap N β hc V (fun U=>Paper.berezin
    (Paper.gaussian (coarseKernel N V)*A U))

/-- No replacement vacuum: the original signed total vacuum equals this
cap-restricted integral and is nonzero. -/
theorem actual_relative_vacuum_ne (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c) :
    (∫ V,∫ Y in actualRelativeCap N,(Paper.wilsonWeight β c (relativeSlice N V Y):ℂ)*
        Paper.berezin (Paper.gaussian (coarseKernel N V)*1)
          ∂freeMeasure N ∂Paper.gaugeMeasure N)≠0 := by
  rw [←actual_relative_integral N β hc (fun _=>1) (Paper.tame_const 1) (fun _ _=>rfl),
    actual_hardTwo_integral N β hc (fun _=>1) (Paper.tame_const 1)]
  exact hardTwo_vacuum_ne N β hc

theorem actual_relative_expectation (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (A : Paper.GaugeField (N*2)→Paper.Grassmann N) (hA : Paper.Tame A)
    (hInv : ∀ T U, A (Paper.gaugeTransform (treeFrame N T) U)=A U) :
    Paper.expectation β c A =
      (∫ V, ∫ Y in actualRelativeCap N,(Paper.wilsonWeight β c (relativeSlice N V Y):ℂ)*
        Paper.berezin (Paper.gaussian (coarseKernel N V)*A (relativeSlice N V Y))
          ∂freeMeasure N ∂Paper.gaugeMeasure N) /
      (∫ V, ∫ Y in actualRelativeCap N,(Paper.wilsonWeight β c (relativeSlice N V Y):ℂ)*
        Paper.berezin (Paper.gaussian (coarseKernel N V)*1)
          ∂freeMeasure N ∂Paper.gaugeMeasure N) := by
  unfold Paper.expectation
  rw [actual_relative_integral N β hc A hA hInv,
    actual_relative_integral N β hc (fun _=>1) (Paper.tame_const 1) (fun _ _=>rfl)]

end
end Step17Source.Occupied.HardTwo
