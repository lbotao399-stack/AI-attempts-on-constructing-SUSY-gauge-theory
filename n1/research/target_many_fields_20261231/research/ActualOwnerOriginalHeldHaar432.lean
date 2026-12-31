import ActualKernelReindex
import XuGap.OriginalNativeRawLinkMarginal944
import Paper.Haar

/-! Original normalized conditional bond law on the LITERAL author
SU(2) group. The gauge-group subtype change is the actual sourceLink
of the kernel reindex, preserving normalized Haar by uniqueness.
No independent coarse interacting law is introduced. -/
noncomputable section
namespace Step17Source.Occupied.Reindex
open MeasureTheory Matrix
open scoped BigOperators
namespace HeldHaar
abbrev OldSU2 := XuGap.ActualSU2HaarU01.SU2
abbrev oldHaar := XuGap.ActualSU2HaarU01.haar
open XuGap.ActualSU2HaarU01 (mat)

def ownerLink (g : OldSU2) : Paper.SU2 :=
  ⟨mat g,XuGap.ActualSU2HaarU01.mat_mem_special g⟩

def ownerSourceMulEquiv : Paper.SU2 ≃* OldSU2 where
  toFun := sourceLink
  invFun := ownerLink
  left_inv := by intro g; apply Subtype.ext; rfl
  right_inv := by intro g; apply XuGap.ActualSU2HaarU01.mat_injective; rfl
  map_mul' := by intro g h; apply XuGap.ActualSU2HaarU01.mat_injective; rfl

theorem sourceLink_continuous : Continuous sourceLink := by
  unfold sourceLink
  exact (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem ownerLink_continuous : Continuous ownerLink :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

def ownerSourceMeasEquiv : Paper.SU2 ≃ᵐ OldSU2 where
  toEquiv := ownerSourceMulEquiv.toEquiv
  measurable_toFun := sourceLink_continuous.measurable
  measurable_invFun := ownerLink_continuous.measurable

theorem ownerSourceHaarPreserving :
    MeasurePreserving ownerSourceMeasEquiv Paper.haar oldHaar := by
  let e := ownerSourceMulEquiv
  let μ := Measure.map e Paper.haar
  letI : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map sourceLink_continuous.measurable.aemeasurable
  letI : Measure.IsMulLeftInvariant μ := by
    constructor
    intro g
    change Measure.map (g*·) (Measure.map e Paper.haar) =
      Measure.map e Paper.haar
    have he_meas : Measurable e := sourceLink_continuous.measurable
    rw [Measure.map_map (measurable_const_mul g) he_meas]
    have he : (g*·) ∘ e = e ∘ (e.symm g*·) := by
      funext x
      change g*e x=e (e.symm g*x)
      rw [map_mul, e.apply_symm_apply]
    rw [he,←Measure.map_map he_meas
      (measurable_const_mul (e.symm g)),Measure.IsMulLeftInvariant.map_mul_left_eq_self]
  exact ⟨ownerSourceMeasEquiv.measurable,
    XuGap.ActualSU2HaarU01.haar_unique μ⟩

/-- Exact old native bond density carried to the actual owner group. -/
def ownerBondDensity (y : ℝ) (q v : Paper.SU2) : ℝ :=
  XuGap.originalNativeBondDensity944 y (sourceLink q) (sourceLink v)

theorem ownerBondUnit (y : ℝ) (hy : 0≤y) (q : Paper.SU2) :
    (∫ v, ownerBondDensity y q v ∂Paper.haar)=1 := by
  change (∫ v, XuGap.originalNativeBondDensity944 y (sourceLink q)
    (ownerSourceMeasEquiv v) ∂Paper.haar)=1
  rw [ownerSourceHaarPreserving.integral_comp']
  exact XuGap.originalNativeBondUnit944 y hy (sourceLink q)

/-- Pointwise old price on the actual author held predictor difference. -/
theorem ownerBondPriceExact (q v : Paper.SU2) :
    XuGap.originalNativeBondPrice944 (sourceLink v*(sourceLink q)⁻¹) =
      1-(Matrix.trace (v*q⁻¹).val).re/2 := by
  have h : sourceLink v*(sourceLink q)⁻¹ = sourceLink (v*q⁻¹) := by
    change ownerSourceMulEquiv v*(ownerSourceMulEquiv q)⁻¹ =
      ownerSourceMulEquiv (v*q⁻¹)
    rw [map_mul,map_inv]
  rw [h]
  rfl

/-- Same held original product probability on the literal author
coarse link roster. Predictor is fixed at this conditional argument. -/
def ownerRosterDensity {I : Type*} [Fintype I] (y : ℝ)
    (q v : I → Paper.SU2) : ℝ :=
  ∏ i : I,ownerBondDensity y (q i) (v i)

theorem ownerRosterUnit {I : Type*} [Fintype I] (y : ℝ) (hy : 0≤y)
    (q : I → Paper.SU2) :
    (∫ v : I → Paper.SU2,ownerRosterDensity y q v
      ∂(Measure.pi fun _ : I => Paper.haar)) = 1 := by
  letI : MeasureSpace Paper.SU2 :=
    {toMeasurableSpace:=inferInstance,volume:=Paper.haar}
  letI : IsProbabilityMeasure (volume : Measure Paper.SU2) := by
    change IsProbabilityMeasure Paper.haar
    infer_instance
  unfold ownerRosterDensity
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun i v => ownerBondDensity y (q i) v)]
  change (∏ i : I, ∫ v : Paper.SU2,ownerBondDensity y (q i) v ∂Paper.haar)=1
  simp only [ownerBondUnit y hy,Finset.prod_const_one]

theorem ownerGaugeKernelUnit (N : ℕ+) (y : ℝ) (hy : 0≤y)
    (q : Paper.GaugeField N) :
    (∫ v : Paper.GaugeField N,ownerRosterDensity y q v ∂Paper.gaugeMeasure N)=1 :=
  ownerRosterUnit y hy q

#print axioms ownerGaugeKernelUnit
#print axioms ownerSourceHaarPreserving
#print axioms ownerBondUnit
#print axioms ownerBondPriceExact
end HeldHaar
end Step17Source.Occupied.Reindex
