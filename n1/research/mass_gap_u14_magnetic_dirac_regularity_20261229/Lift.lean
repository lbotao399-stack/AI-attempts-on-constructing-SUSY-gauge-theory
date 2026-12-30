import Regularity.Torus

/-!
# Lifting almost everywhere properties from the original cell to every translate
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)


open XuGap.NativePTransitions947 (shiftVec)

theorem lattice_period {B : Type*} {f : Vec → B}
    (p : ∀ x i, f (x+e i) = f x) (k : Shift) :
    ∀ x, f (shiftVec k x) = f x := by
  have a (s : Finset (Fin 4)) : Function.Periodic f (∑ i ∈ s, k i • e i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact fun x => by rw [add_zero]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact ((show Function.Periodic f (e i) from fun x => p x i).zsmul _).add_period ih
  have r : (∑ i, k i • e i) = fun i => (k i:ℝ) := by
    funext i
    simp [Finset.sum_apply,Pi.smul_apply,e,Pi.single_apply,zsmul_eq_mul]
  have t := a Finset.univ
  rw [r] at t
  exact t

theorem floor_cell (x : Vec) :
    shiftVec (fun i => -⌊x i⌋) x ∈ unitCell := by
  intro i _
  simp only [shiftVec,Int.cast_neg,←sub_eq_add_neg]
  exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

theorem ae_periodic {P : Vec → Prop} (p : ∀ x i, P (x+e i) ↔ P x)
    (h : ∀ᵐ x ∂unitMeasure, P x) : ∀ᵐ x ∂volume, P x := by
  have m : MeasurableSet unitCell := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have t : ∀ᵐ x ∂(volume : Measure Vec), x ∈ unitCell → P x := (ae_restrict_iff' m).mp h
  have r (k : Shift) : ∀ᵐ x ∂(volume : Measure Vec),
      shiftVec k x ∈ unitCell → P (shiftVec k x) :=
    (measurePreserving_add_right volume (fun i => (k i:ℝ))).quasiMeasurePreserving.ae t
  filter_upwards [ae_all_iff.mpr r] with x g
  have e := lattice_period (f:=P) (fun x i => propext (p x i)) (fun i => -⌊x i⌋) x
  exact e.mp (g _ (floor_cell x))

theorem equal_near {P : Vec → Prop} {f g : Vec → ℂ} {a : Vec} {r : ℝ}
    (p : ∀ x i, P (x+e i) ↔ P x) (h : ∀ᵐ x ∂unitMeasure, P x)
    (hf : Continuous f) (hg : Continuous g)
    (q : ∀ x, dist x a < r → P x → f x = g x) :
    Set.EqOn f g (Metric.ball a r) := by
  apply Measure.eqOn_open_of_ae_eq (μ:=volume) _ Metric.isOpen_ball hf.continuousOn hg.continuousOn
  apply (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr
  filter_upwards [ae_periodic p h] with x u hx
  exact q x hx u

#print axioms XuGap.MagneticGrid.Regularity.lattice_period
#print axioms XuGap.MagneticGrid.Regularity.floor_cell
#print axioms XuGap.MagneticGrid.Regularity.ae_periodic
#print axioms XuGap.MagneticGrid.Regularity.equal_near

end XuGap.MagneticGrid.Regularity
