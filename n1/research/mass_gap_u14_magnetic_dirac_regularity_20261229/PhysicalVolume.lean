import Regularity.PhysicalBox

/-!
# Exact physical test volumes before either ordered limit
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
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)


open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {s : Selection} {x y : CellSpace}

open XuGap.ActualFiniteSU2OverlapU01 (Config Site linkMeasure)
open XuGap.MagneticFock947
variable {n K : ℕ} [NeZero n] {B R δ c D : ℝ} {a b : Vec} {h k : C(UnitBox,ℝ)}

variable {p : PatchChoice} {A : Config n} {β : ℝ}

variable {S : MagneticScales} {M : ℕ} {ρ Q : ℝ} {u : Micro S} {f g : Vec → ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (r : Micro S) : NeZero r.side := ⟨(micro_side r).ne'⟩

variable {N : ℕ} {P : ℝ}

variable {t d : ℝ} {φ ψ : Vec → ℝ}

def fits (d : ℝ) (f : Vec → ℝ) := ∀ x ∈ tsupport f, 4*‖x‖ < d

theorem fits.central_support (v : 0 < d) (q : fits d f) (u : f (physicalPoint d a) ≠ 0) :
    central a := by
  have p := central_embedding (q _ (subset_tsupport f u))
  rwa [recover_cell v] at p

theorem physical_volume (v : 0 < d) (q : fits d f) :
    d^4 * (∫ y, physicalTest d f y ∂unitMeasure) = ∫ x, f x := by
  have w : ∀ x ∉ unitCell, physicalTest d f x = 0 := by
    intro x h
    by_contra a
    exact h (q.central_support v a).cell
  rw [unitMeasure,setIntegral_eq_integral_of_forall_compl_eq_zero w]
  have j := integral_sub_right_eq_self (μ:=volume) (fun x : Vec => f (d • x)) originCell
  have m : Module.finrank ℝ Vec = 4 := by rw [Module.finrank_pi,Fintype.card_fin]
  change d^4 * (∫ x : Vec, f (d • (x - originCell))) = _
  rw [j,Measure.integral_comp_smul_of_nonneg _ _ d (hR:=v.le),m,smul_eq_mul,
    mul_inv_cancel_left₀ (pow_ne_zero _ v.ne')]

theorem physical_volume_pair (v : 0 < d) (h : fits d f) (j : fits d g) :
    d^8 * (∫ y, physicalTest d f y ∂unitMeasure) * (∫ y, physicalTest d g y ∂unitMeasure) =
      (∫ x, f x) * ∫ x, g x := by
  rw [←physical_volume v h,←physical_volume v j]
  ring

theorem fits.eventually (q : HasCompactSupport f) : ∀ᶠ d : ℝ in atTop, fits d f := by
  obtain ⟨r,h⟩ := (show IsCompact (tsupport f) from q).isBounded.exists_norm_le
  filter_upwards [eventually_gt_atTop (4*r)] with d u x v
  linarith [h x v]

#print axioms XuGap.MagneticGrid.Regularity.fits
#print axioms XuGap.MagneticGrid.Regularity.fits.central_support
#print axioms XuGap.MagneticGrid.Regularity.physical_volume
#print axioms XuGap.MagneticGrid.Regularity.physical_volume_pair
#print axioms XuGap.MagneticGrid.Regularity.fits.eventually

end XuGap.MagneticGrid.Regularity
