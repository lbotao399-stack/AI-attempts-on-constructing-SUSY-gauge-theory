import RegularWeak

/-!
# Pointwise magnetic descent and uniqueness of continuous representatives
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform BigOperators ComplexConjugate
open MeasureTheory Topology Filter
open XuGap.NativePTransitions947 (Vec Shift shiftVec)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

variable {ε : ℝ} {u f g : Vec → Fiber}
open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)
local instance : IsProbabilityMeasure unitMeasure := unitMeasure_probability
open Metric
variable {k l : Shift} {K L : Set Vec}

theorem extension_periodic (a : ContDiff ℝ ∞ f) (h : f =ᵐ[volume] seamExtension u) :
    periodicColor f := by
  have t (k : Shift) :
      f ∘ shiftVec k = fun x => fiberAct (twistRead k x) (f x) := by
    apply (Continuous.ae_eq_iff_eq volume
      (a.continuous.comp (regular_translate k).continuous) (regular_twist k a).continuous).mp
    filter_upwards [h,(translate_measure k).1.quasiMeasurePreserving.ae_eq h] with x b q
    simp only [Function.comp_apply] at *
    rw [q,seam_extension_shift,b]
  intro x i
  rw [←translate_axis]
  exact congrFun (t (axisWinding i)) x

theorem extension_descends {X : CellSpace} (a : Continuous f)
    (h : f =ᵐ[volume] seamExtension X) : physicalField a = X := by
  apply Lp.ext
  have m : f =ᵐ[unitMeasure] seamExtension X := ae_restrict_of_ae h
  filter_upwards [field_eval a,m,extension_unit X] with x b c d
  exact b.trans (c.trans d)

theorem smooth_ae_periods (q : f =ᵐ[unitMeasure] g) (a : periodicColor f)
    (b : periodicColor g) : f =ᵐ[volume] g := by
  have r : ∀ᵐ x, x ∈ unitCell → f x = g x :=
    (ae_restrict_iff' (MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ico))).mp q
  have t : ∀ᵐ x, ∀ k : Shift, shiftVec k x ∈ unitCell → f (shiftVec k x) = g (shiftVec k x) :=
    ae_all_iff.mpr fun k => (translate_measure k).1.quasiMeasurePreserving.ae r
  filter_upwards [t] with x h
  have c : shiftVec (-tileIndex x) x ∈ unitCell :=
    tile_index_zero.mp (by rw [(tile_shift _ _).1,add_neg_cancel])
  have d := h _ c
  rw [all_periods a,all_periods b] at d
  exact fiber_injective _ d

theorem cell_unique (a : Continuous f) (b : Continuous g) (c : periodicColor f)
    (d : periodicColor g) (q : physicalField a = physicalField b) :
    f = g := by
  have e := field_eval a
  rw [q] at e
  apply (Continuous.ae_eq_iff_eq volume a b).mp
  apply smooth_ae_periods _ c d
  filter_upwards [e,field_eval b] with x p t
  exact p.symm.trans t

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.extension_periodic
#print axioms XuGap.MagneticGrid.extension_descends
#print axioms XuGap.MagneticGrid.smooth_ae_periods
#print axioms XuGap.MagneticGrid.cell_unique
