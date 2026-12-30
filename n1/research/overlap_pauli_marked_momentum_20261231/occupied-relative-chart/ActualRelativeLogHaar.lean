import ActualPrincipalSU2Log

/-! Exact measurable principal-log change of variables of the actual
restricted product Haar source. The measure in the Lie coordinates is
the pushforward of actual normalized compact Haar (restricted only
where the physical weight is supported), NOT a freely selected
Gaussian or a claimed Lebesgue density. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Classical Matrix Complex MeasureTheory Unitary NormedSpace
open scoped BigOperators Matrix.Norms.L2Operator Real Topology
attribute [local instance] YM.CF.opCStarAlgebra
local instance : MeasurableSpace (unitary Mat2) := borel _
local instance : BorelSpace (unitary Mat2) := ⟨rfl⟩
local instance : MeasurableSpace (selfAdjoint Mat2) := borel _
local instance : BorelSpace (selfAdjoint Mat2) := ⟨rfl⟩
variable (N : ℕ+)

abbrev HermitianField := FreeIndex N→selfAdjoint Mat2

theorem fundamentalUnitary_continuous :
    Continuous (fundamentalUnitary : Paper.SU2→unitary Mat2) :=
  continuous_subtype_val.subtype_mk _

theorem principalField_continuousOn :
    ContinuousOn (fun Y : FreeField N=>fun e : FreeIndex N=>principalHermitian (Y e))
      (actualRelativeCap N) := by
  apply continuousOn_pi.mpr
  intro e
  unfold principalHermitian
  apply Unitary.continuousOn_argSelfAdjoint.comp
    ((fundamentalUnitary_continuous.comp (continuous_apply e)).continuousOn)
  intro Y hY
  change fundamentalUnitary (Y e)∈Metric.ball (1:unitary Mat2) 2
  change dist (fundamentalUnitary (Y e)) 1 < 2
  rw [Subtype.dist_eq,dist_eq_norm]
  change ‖(Y e).val-1‖<2
  exact (actual_relative_strict_unit N Y hY e).trans (by norm_num)

/-- Extend by zero ONLY outside the chosen compact physical cap; that
outside region contributes zero actual Wilson weight. -/
def principalField (Y : FreeField N) : HermitianField N :=
  (actualRelativeCap N).piecewise (fun Y e=>principalHermitian (Y e)) (fun _ _=>0) Y

theorem principalField_measurable : Measurable (principalField N) :=
  (principalField_continuousOn N).measurable_piecewise continuous_const.continuousOn
    (actualRelativeCap_measurable N)

theorem principalField_at (Y : FreeField N) (hY : Y∈actualRelativeCap N)
    (e : FreeIndex N) : principalField N Y e=principalHermitian (Y e) := by
  unfold principalField
  rw [Set.piecewise_eq_of_mem _ _ _ hY]

/-- Convert a unitary to the fundamental SU(2) subtype when its actual
determinant is one. The fixed unit value elsewhere is a measurable
extension, never a substituted physical gauge link on the chart image. -/
def su2OfUnitary (u : unitary Mat2) : Paper.SU2 :=
  if h : Matrix.det u.val=1 then
    ⟨u.val,(Matrix.mem_specialUnitaryGroup_iff.mpr ⟨u.property,h⟩)⟩
  else 1

theorem su2OfUnitary_measurable : Measurable su2OfUnitary := by
  let s : Set (unitary Mat2) := {u | Matrix.det u.val=1}
  have hs : MeasurableSet s := (isClosed_eq (Continuous.matrix_det continuous_subtype_val)
    continuous_const).measurableSet
  let f : s → Paper.SU2 := fun u=>⟨u.val.val,
    Matrix.mem_specialUnitaryGroup_iff.mpr ⟨u.val.property,u.property⟩⟩
  have hf : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact Measurable.dite hf.measurable (g:=fun _ : (sᶜ : Set (unitary Mat2))=>(1:Paper.SU2)) measurable_const hs

theorem su2OfUnitary_fundamental (g : Paper.SU2) :
    su2OfUnitary (fundamentalUnitary g)=g := by
  unfold su2OfUnitary
  have he : Matrix.det (fundamentalUnitary g).val=1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp g.property).2
  rw [dif_pos he]
  rfl

/-- Exponential reconstruction of the physical relative compact array.
The outside-image extension is specified explicitly. -/
def expPrincipalField (X : HermitianField N) : FreeField N :=
  fun e=>su2OfUnitary (selfAdjoint.expUnitary (X e))

theorem expPrincipalField_measurable : Measurable (expPrincipalField N) :=
  measurable_pi_iff.mpr fun e=>su2OfUnitary_measurable.comp
    (selfAdjoint.continuous_expUnitary.measurable.comp (measurable_pi_apply e))

theorem expPrincipalField_recover (Y : FreeField N) (hY : Y∈actualRelativeCap N) :
    expPrincipalField N (principalField N Y)=Y := by
  funext e
  change su2OfUnitary (selfAdjoint.expUnitary (principalField N Y e))=Y e
  rw [principalField_at N Y hY e]
  have h : Paper.size (Y e)<2 := (actual_relative_strict_unit N Y hY e).trans (by norm_num)
  have he : selfAdjoint.expUnitary (principalHermitian (Y e))=fundamentalUnitary (Y e) :=
    expUnitary_argSelfAdjoint (u:=fundamentalUnitary (Y e)) h
  rw [he,su2OfUnitary_fundamental]

/-- The actual (not renormalized) finite Haar chart measure. Its
Lebesgue density is deliberately NOT asserted by this theorem. -/
def logHaar : Measure (HermitianField N) :=
  Measure.map (principalField N) ((freeMeasure N).restrict (actualRelativeCap N))

theorem logHaar_total : logHaar N Set.univ=(freeMeasure N) (actualRelativeCap N) := by
  unfold logHaar
  rw [Measure.map_apply (principalField_measurable N) MeasurableSet.univ]
  simp

/-- The true pushed Haar weight lives on the certified small traceless
Hermitian subspace, not on an unconstrained U(2) Lie algebra. -/
theorem logHaar_traceless_small :
    ∀ᵐ X ∂logHaar N, ∀ e : FreeIndex N,
      Matrix.trace ((X e : selfAdjoint Mat2):Mat2)=0 ∧ ‖X e‖<Real.pi/2 := by
  unfold logHaar
  have hm : MeasurableSet {X : HermitianField N | ∀ e : FreeIndex N,
      Matrix.trace ((X e : selfAdjoint Mat2):Mat2)=0 ∧ ‖X e‖<Real.pi/2} := by
    have he : {X : HermitianField N | ∀ e : FreeIndex N,
      Matrix.trace ((X e : selfAdjoint Mat2):Mat2)=0 ∧ ‖X e‖<Real.pi/2} =
      ⋂ e : FreeIndex N,{X : HermitianField N |
      Matrix.trace ((X e : selfAdjoint Mat2):Mat2)=0 ∧ ‖X e‖<Real.pi/2} := by ext X; simp
    rw [he]; apply MeasurableSet.iInter
    intro e
    exact (measurableSet_eq_fun (Continuous.matrix_trace (continuous_subtype_val.comp
        (continuous_apply e))).measurable measurable_const).inter
      (measurableSet_lt ((continuous_apply e).norm.measurable) measurable_const)
  rw [ae_map_iff (principalField_measurable N).aemeasurable hm]
  filter_upwards [ae_restrict_mem (actualRelativeCap_measurable N)] with Y hY
  intro e
  rw [principalField_at N Y hY e]
  have h : Paper.size (Y e)<1 := actual_relative_strict_unit N Y hY e
  exact ⟨principalHermitian_traceless (Y e) h,principalHermitian_small (Y e) h⟩

theorem relativeSlice_measurable (V : Paper.GaugeField N) :
    Measurable (relativeSlice N V) := by
  unfold relativeSlice treeSlice joinTree restore
  exact (restore_measurable N V).comp
    ((splitTree N).symm.measurable.comp (measurable_const.prodMk
      (relativeFree N V).measurable))

/-- Exact scalar-product/integral change of variables into the real
selfadjoint logarithmic coordinates using actual Haar pushforward.
Only a measurable integrand is needed, no positivity. -/
theorem actual_logHaar_read (V : Paper.GaugeField N)
    (q : Paper.GaugeField (N*2)→ℂ) (hq : Measurable q) :
    (∫ Y in actualRelativeCap N,q (relativeSlice N V Y) ∂freeMeasure N)=
      ∫ X,q (relativeSlice N V (expPrincipalField N X)) ∂logHaar N := by
  let f : HermitianField N→ℂ := fun X=>q (relativeSlice N V (expPrincipalField N X))
  have hf : Measurable f := hq.comp ((relativeSlice_measurable N V).comp (expPrincipalField_measurable N))
  unfold logHaar
  have hi := integral_map (μ:=(freeMeasure N).restrict (actualRelativeCap N)) (principalField_measurable N).aemeasurable
    (f:=f) hf.aestronglyMeasurable
  rw [show (fun X : HermitianField N=>q (relativeSlice N V (expPrincipalField N X)))=f from rfl,hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (actualRelativeCap_measurable N)] with Y hY
  unfold f
  rw [expPrincipalField_recover N Y hY]

/-- Actual undivided, full joined color-resolved marked coefficient on
the true log-Haar measure, with chart support and normalization exact. -/
theorem actual_logHaar_jointCoefficient (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (V : Paper.GaugeField N) (l : List (RawPhysicalMark N)) :
    fineGaugeCoefficient N β c (jointGaugeWord N l) V=
      ∫ X,(Paper.wilsonWeight β c (relativeSlice N V (expPrincipalField N X)):ℂ)*
        jointGaugeWord N l (relativeSlice N V (expPrincipalField N X)) ∂logHaar N := by
  rw [actual_relative_jointCoefficient N β hc]
  exact actual_logHaar_read N V (fun U=>(Paper.wilsonWeight β c U:ℂ)*jointGaugeWord N l U)
    ((Complex.continuous_ofReal.comp (Paper.wilsonFamily N β hc).continuous).measurable.mul
      (jointGaugeWord_continuous N l).measurable)

/-- The COMPLETE signed actual physical Grassmann/Berezin integral on
the actual log-Haar coordinate measure, with the literal same V. -/
theorem actual_logHaar_integral (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (A : Paper.GaugeField (N*2)→Paper.Grassmann N) (hA : Paper.Tame A)
    (hInv : ∀ T U,A (Paper.gaugeTransform (treeFrame N T) U)=A U) :
    Paper.latticeIntegral β c A =
      ∫ V, ∫ X,(Paper.wilsonWeight β c (relativeSlice N V (expPrincipalField N X)):ℂ)*
        Paper.berezin (Paper.gaussian (coarseKernel N V)*A (relativeSlice N V (expPrincipalField N X)))
          ∂logHaar N ∂Paper.gaugeMeasure N := by
  rw [actual_relative_integral N β hc A hA hInv]
  congr 1
  funext V
  let L : Paper.Grassmann N →ₗ[ℂ] ℂ :=
    Paper.berezin.comp (LinearMap.mulLeft ℂ (Paper.gaussian (coarseKernel N V)))
  have hm : Measurable (fun U=>Paper.berezin (Paper.gaussian (coarseKernel N V)*A U)) :=
    (hA L).1
  exact actual_logHaar_read N V (fun U=>(Paper.wilsonWeight β c U:ℂ)*
      Paper.berezin (Paper.gaussian (coarseKernel N V)*A U))
    ((Complex.continuous_ofReal.comp (Paper.wilsonFamily N β hc).continuous).measurable.mul hm)

theorem actual_logHaar_vacuum_ne (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c) :
    (∫ V,∫ X,(Paper.wilsonWeight β c (relativeSlice N V (expPrincipalField N X)):ℂ)*
      Paper.berezin (Paper.gaussian (coarseKernel N V)*1)
        ∂logHaar N ∂Paper.gaugeMeasure N)≠0 := by
  rw [←actual_logHaar_integral N β hc (fun _=>1) (Paper.tame_const 1) (fun _ _=>rfl),
    actual_hardTwo_integral N β hc (fun _=>1) (Paper.tame_const 1)]
  exact hardTwo_vacuum_ne N β hc

/-- Actual same signed normalized read in principal Hermitian coordinates. -/
def logHaarIntegral (β : ℝ) (c : Paper.SU2→ℝ)
    (A : Paper.GaugeField (N*2)→Paper.Grassmann N) : ℂ :=
  ∫ V, ∫ X,(Paper.wilsonWeight β c (relativeSlice N V (expPrincipalField N X)):ℂ)*
    Paper.berezin (Paper.gaussian (coarseKernel N V)*A (relativeSlice N V (expPrincipalField N X)))
      ∂logHaar N ∂Paper.gaugeMeasure N

theorem actual_logHaar_expectation (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (A : Paper.GaugeField (N*2)→Paper.Grassmann N) (hA : Paper.Tame A)
    (hInv : ∀ T U,A (Paper.gaugeTransform (treeFrame N T) U)=A U) :
    Paper.expectation β c A =
      logHaarIntegral N β c A / logHaarIntegral N β c (fun _=>1) := by
  unfold Paper.expectation logHaarIntegral
  rw [actual_logHaar_integral N β hc A hA hInv,
    actual_logHaar_integral N β hc (fun _=>1) (Paper.tame_const 1) (fun _ _=>rfl)]

/-- Direct literal all-label sampled physical correlation on the
actual log-Haar pushforward; original order and quadrature unchanged. -/
theorem actual_logHaar_correlation {k : ℕ} (a β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (Z : Matrix Paper.Field Paper.Field ℂ) (l : Fin k→Paper.Field)
    (f : (Fin k→Paper.Space)→ℂ) :
    Paper.latticeCorrelation (N:=N) a β c Z l f =
      ∑ x : Fin k→Paper.Lattice N,(a:ℂ)^(4*k)*f (fun j=>Paper.position a (x j))*
        (logHaarIntegral N β c (literalRenormWord N Z x l) /
          logHaarIntegral N β c (fun _=>1)) := by
  unfold Paper.latticeCorrelation
  apply Finset.sum_congr rfl
  intro x _
  rw [show (fun U=> (List.ofFn fun j=>∑ m,Z (l j) m • Paper.latticeField (x j) U m).prod) =
      literalRenormWord N Z x l from rfl]
  exact congrArg (fun z : ℂ=>(a:ℂ)^(4*k)*f (fun j=>Paper.position a (x j))*z)
    (actual_logHaar_expectation N β hc _ (literalRenormWord_tame N Z x l)
      (fun T U=>rootFrame_literalRenormWord N T U Z x l))

end
end Step17Source.Occupied.HardTwo
