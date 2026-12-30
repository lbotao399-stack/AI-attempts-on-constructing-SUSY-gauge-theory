import Regularity.Observability
import Regularity.PairBound

/-!
# From the strong field on the cover to the original Hilbert-space coefficients
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open Finset

open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)


variable {a x : Vec} {z C L K ε : ℝ} {N : ℕ} {u : Vec → Fiber}

variable {X Y : HCell} {f : Vec → ℝ}

theorem mass_multiplier (r : u =ᵐ[unitMeasure] X)
    (h : ∀ᵐ z ∂unitMeasure, Y z = (f z:ℂ) • X z) :
    Integrable (fun x => f x * density u x) unitMeasure ∧
    (⟪X,Y⟫_ℂ).re = ∫ x, f x * density u x ∂unitMeasure := by
  have i := MeasureTheory.L2.integrable_inner (𝕜:=ℂ) X Y
  have e : (fun x => (⟪X x,Y x⟫_ℂ).re) =ᵐ[unitMeasure] (fun x => f x * density u x) := by
    filter_upwards [r,h] with y p q
    dsimp only [density]
    rw [q,p,inner_smul_right,inner_self_eq_norm_sq_to_K]
    change ((f y:ℂ)*(‖X y‖:ℂ)^2).re = _
    rw [←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]
  refine ⟨i.re.congr e,?_⟩
  rw [MeasureTheory.L2.inner_def,←integral_congr_ae e]
  exact (integral_re i).symm

theorem cell_mass_norm (r : u =ᵐ[unitMeasure] X) : fullMass u = ‖X‖^2 := by
  have h := (mass_multiplier (Y:=X) (f:=fun _ => 1) r
    (Eventually.of_forall (fun x => by rw [Complex.ofReal_one,one_smul]))).2
  rw [fullMass_eq]
  simp only [density,one_mul,inner_self_eq_norm_sq_to_K] at h
  change ((‖X‖:ℂ)^2).re = _ at h
  rw [←Complex.ofReal_pow,Complex.ofReal_re] at h
  exact h.symm

theorem localMass_cell (u : Vec → Fiber) (d : disk a z ⊆ unitCell) :
    localMass a z u = ∫ x, portion (disk a z) u x ∂unitMeasure := by
  rw [localMass,portion,integral_indicator (disk_measurable _ _),
    integral_indicator (disk_measurable _ _),unitMeasure,Measure.restrict_restrict_of_subset d]

theorem local_response (r : u =ᵐ[unitMeasure] X) (p : Test u) (b : a ∈ box) (m : z ≤ 1)
    (d : disk a z ⊆ unitCell) (y : ∀ᵐ x ∂unitMeasure, Y x = (f x:ℂ) • X x)
    (g : ∀ x ∈ unitCell, 0 ≤ f x) (s : ∀ x ∈ disk a z, L ≤ f x) :
    L * localMass a z u ≤ (⟪X,Y⟫_ℂ).re := by
  obtain ⟨i,e⟩ := mass_multiplier r y
  rw [e,localMass_cell _ d,←integral_const_mul]
  apply integral_mono_ae (((p.portion_disk b m).restrict (s:=unitCell)).const_mul L) i
  filter_upwards [ae_cell] with x hx
  by_cases t : x ∈ disk a z
  · rw [portion,Set.indicator_of_mem t]
    exact mul_le_mul_of_nonneg_right (s x t) (sq_nonneg _)
  rw [portion,Set.indicator_of_not_mem t,mul_zero]
  exact mul_nonneg (g x hx) (sq_nonneg _)

#print axioms XuGap.MagneticGrid.Regularity.mass_multiplier
#print axioms XuGap.MagneticGrid.Regularity.cell_mass_norm
#print axioms XuGap.MagneticGrid.Regularity.localMass_cell
#print axioms XuGap.MagneticGrid.Regularity.local_response

end XuGap.MagneticGrid.Regularity
