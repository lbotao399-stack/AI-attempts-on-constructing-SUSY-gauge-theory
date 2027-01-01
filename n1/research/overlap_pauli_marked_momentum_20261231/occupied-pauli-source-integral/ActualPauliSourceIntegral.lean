import ActualPauliLogHaarProduct

/-! Exact actual full signed physical target integral and sampled
Schwinger source on the finite Pauli-product Lebesgue density.
No substitute action, no changed signed vacuum, no factorization
of the actual Wilson/Grassmann weight. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Classical Matrix Complex MeasureTheory Set
open scoped BigOperators ENNReal Topology Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
local instance : MeasurableSpace (selfAdjoint Mat2) := borel _
local instance : BorelSpace (selfAdjoint Mat2) := ⟨rfl⟩
variable (N:ℕ+)

def pauliFieldWrite (z:FreeIndex N→P3) : HermitianField N :=
  fun e=>⟨pauliMat (z e),pauliMat_hermitian (z e)⟩

def pauliExpField (z:FreeIndex N→P3) : FreeField N :=
  expPrincipalField N (pauliFieldWrite N z)

theorem pauliMat_continuous : Continuous pauliMat := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pauliMat] <;> fun_prop

theorem pauliFieldWrite_continuous : Continuous (pauliFieldWrite N) := by
  apply continuous_pi
  intro e
  exact (pauliMat_continuous.comp (continuous_apply e)).subtype_mk _

theorem pauliExpField_measurable : Measurable (pauliExpField N) :=
  (expPrincipalField_measurable N).comp (pauliFieldWrite_continuous N).measurable

theorem pauliFieldWrite_read_ae :
    ∀ᵐ X ∂logHaar N,pauliFieldWrite N (pauliFieldRead N X)=X := by
  filter_upwards [logHaar_traceless_small N] with X hX
  funext e
  apply Subtype.ext
  exact pauliMat_read (X e).property (hX e).1

/-- Exact reconstructed source chart with identical underlying bare
measure, whenever the original integrand is measurable. The ensuing
actual latticeIntegral and correlation instantiate the entire physical
source, not an abstract surrogate. -/
theorem actual_pauli_logHaar_read (V:Paper.GaugeField N)
    (q:Paper.GaugeField (N*2)→ℂ) (hq:Measurable q) :
    (∫ X,q (relativeSlice N V (expPrincipalField N X)) ∂logHaar N) =
      ∫ z,q (relativeSlice N V (pauliExpField N z)) ∂actualPauliProductHaar N := by
  rw [←actual_logHaar_pauli_product]
  let f : (FreeIndex N→P3)→ℂ := fun z=>q (relativeSlice N V (pauliExpField N z))
  have hf : Measurable f := hq.comp ((relativeSlice_measurable N V).comp (pauliExpField_measurable N))
  rw [show (fun z=>q (relativeSlice N V (pauliExpField N z)))=f from rfl,
    integral_map (pauliFieldRead_measurable N).aemeasurable hf.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [pauliFieldWrite_read_ae N] with X hX
  unfold f pauliExpField
  rw [hX]

/-- The ENTIRE actual same signed Grassmann/Berezin integral in
literal Pauli coordinates. The measure is the actual product of
restricted normalized Haar densities derived, not assumed. -/
def pauliSourceIntegral (β:ℝ) (c:Paper.SU2→ℝ)
    (A:Paper.GaugeField (N*2)→Paper.Grassmann N) : ℂ :=
  ∫ V, ∫ z,(Paper.wilsonWeight β c (relativeSlice N V (pauliExpField N z)):ℂ)*
    Paper.berezin (Paper.gaussian (coarseKernel N V)*A (relativeSlice N V (pauliExpField N z)))
      ∂actualPauliProductHaar N ∂Paper.gaugeMeasure N

theorem actual_pauliSource_integral (β:ℝ) {c:Paper.SU2→ℝ} (hc:Paper.IsCutoff c)
    (A:Paper.GaugeField (N*2)→Paper.Grassmann N) (hA:Paper.Tame A)
    (hInv:∀ T U,A (Paper.gaugeTransform (treeFrame N T) U)=A U) :
    Paper.latticeIntegral β c A=pauliSourceIntegral N β c A := by
  rw [actual_logHaar_integral N β hc A hA hInv]
  unfold pauliSourceIntegral
  congr 1
  funext V
  let L : Paper.Grassmann N→ₗ[ℂ]ℂ :=
    Paper.berezin.comp (LinearMap.mulLeft ℂ (Paper.gaussian (coarseKernel N V)))
  have hm : Measurable (fun U=>Paper.berezin (Paper.gaussian (coarseKernel N V)*A U)) :=
    (hA L).1
  exact actual_pauli_logHaar_read N V
    (fun U=>(Paper.wilsonWeight β c U:ℂ)*Paper.berezin (Paper.gaussian (coarseKernel N V)*A U))
    ((Complex.continuous_ofReal.comp (Paper.wilsonFamily N β hc).continuous).measurable.mul hm)

/-- The same actual nonzero signed total vacuum, not a product or
conditional division of interacting vacuum coefficients. -/
theorem pauliSource_vacuum_ne (β:ℝ) {c:Paper.SU2→ℝ} (hc:Paper.IsCutoff c) :
    pauliSourceIntegral N β c (fun _=>1)≠0 := by
  rw [←actual_pauliSource_integral N β hc (fun _=>1) (Paper.tame_const 1) (fun _ _=>rfl),
    actual_hardTwo_integral N β hc (fun _=>1) (Paper.tame_const 1)]
  exact hardTwo_vacuum_ne N β hc

theorem actual_pauliSource_expectation (β:ℝ) {c:Paper.SU2→ℝ} (hc:Paper.IsCutoff c)
    (A:Paper.GaugeField (N*2)→Paper.Grassmann N) (hA:Paper.Tame A)
    (hInv:∀ T U,A (Paper.gaugeTransform (treeFrame N T) U)=A U) :
    Paper.expectation β c A =
      pauliSourceIntegral N β c A / pauliSourceIntegral N β c (fun _=>1) := by
  unfold Paper.expectation
  rw [actual_pauliSource_integral N β hc A hA hInv,
    actual_pauliSource_integral N β hc (fun _=>1) (Paper.tame_const 1) (fun _ _=>rfl)]

/-- Every literal field label, renormalization matrix, sampled order,
quadrature factor and complete centered source in the original target
is now on the actual Pauli-product density. Same total denominator. -/
theorem actual_pauliSource_correlation {k:ℕ} (a β:ℝ) {c:Paper.SU2→ℝ} (hc:Paper.IsCutoff c)
    (Z:Matrix Paper.Field Paper.Field ℂ) (l:Fin k→Paper.Field)
    (f:(Fin k→Paper.Space)→ℂ) :
    Paper.latticeCorrelation (N:=N) a β c Z l f =
      ∑ x : Fin k→Paper.Lattice N,(a:ℂ)^(4*k)*f (fun j=>Paper.position a (x j))*
        (pauliSourceIntegral N β c (literalRenormWord N Z x l)/
          pauliSourceIntegral N β c (fun _=>1)) := by
  unfold Paper.latticeCorrelation
  apply Finset.sum_congr rfl
  intro x _
  rw [show (fun U=>(List.ofFn fun j=>∑ m,Z (l j) m • Paper.latticeField (x j) U m).prod)=
      literalRenormWord N Z x l from rfl]
  exact congrArg (fun z:ℂ=>(a:ℂ)^(4*k)*f (fun j=>Paper.position a (x j))*z)
    (actual_pauliSource_expectation N β hc _ (literalRenormWord_tame N Z x l)
      (fun T U=>rootFrame_literalRenormWord N T U Z x l))

end
end Step17Source.Occupied.HardTwo
