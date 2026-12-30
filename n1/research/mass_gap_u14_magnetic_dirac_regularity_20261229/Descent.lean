import Regularity.RapidSeries

/-!
# A genuine smooth periodic representative on the original half-open cube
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
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure unitMeasure := unitMeasure_probability


def coeff (f : Vec → ℂ) (k : Shift) := ∫ x, mode (-k) x * f x ∂unitMeasure

def toTorus {f : Vec → ℂ} (h : MemLp f 2 unitMeasure) : Lp ℂ 2 (volume : Measure T4) :=
  (h.comp_measurePreserving unwrap_preserves).toLp (f ∘ unwrap)

theorem on_torus {f : Vec → ℂ} (h : MemLp f 2 unitMeasure) :
    toTorus h =ᵐ[volume] (f ∘ unwrap) :=
  (h.comp_measurePreserving unwrap_preserves).coeFn_toLp

theorem torus_coeff {f : Vec → ℂ} (h : MemLp f 2 unitMeasure) (k : Shift) :
    mFourierCoeff (toTorus h) k = coeff f k := by
  have a : AEStronglyMeasurable (fun x => mode (-k) x * f x) unitMeasure :=
    ((mFourier (-k)).continuous.comp wrap_continuous).aestronglyMeasurable.mul h.1
  rw [coeff,←unwrap_preserves.map_eq]
  rw [←unwrap_preserves.map_eq] at a
  rw [integral_map unwrap_preserves.aemeasurable a]
  apply integral_congr_ae
  filter_upwards [on_torus h] with t e
  rw [e,Function.comp_apply,mode,wrap_unwrap,smul_eq_mul]

def uniformSum (a : Shift → ℂ) : C(T4,ℂ) := ∑' k : Shift, a k • mFourier k

theorem uniform_series {a : Shift → ℂ} (h : Rapid a) :
    HasSum (fun k => a k • mFourier k) (uniformSum a) := by
  have t : Summable (fun k => a k • mFourier k) := by
    refine Summable.of_norm_bounded _ h.summable.norm ?_
    intro k
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    rw [ContinuousMap.smul_apply,smul_eq_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (((mFourier k).norm_coe_le_norm t).trans_eq mFourier_norm)
  exact t.hasSum

theorem uniform_eval {a : Shift → ℂ} (h : Rapid a) (x : Vec) :
    uniformSum a (wrap x) = synthesis a x := by
  have t := (ContinuousMap.evalCLM ℂ (wrap x)).hasSum (uniform_series h)
  symm
  apply HasSum.tsum_eq
  simpa only [map_smul,smul_eq_mul,ContinuousMap.evalCLM_apply,mode] using t

theorem uniform_coe {f : Vec → ℂ} (h : MemLp f 2 unitMeasure) (p : Rapid (coeff f)) :
    (uniformSum (coeff f) : T4 → ℂ) =ᵐ[volume] toTorus h := by
  let g := uniformSum (coeff f)
  have b := (ContinuousMap.toLp 2 volume ℂ).hasSum (uniform_series p)
  have d := hasSum_mFourier_series_L2 (toTorus h)
  simp only [map_smul] at b
  simp only [torus_coeff h] at d
  have y : ContinuousMap.toLp 2 volume ℂ g = toTorus h := b.unique d
  rw [←y]
  exact (ContinuousMap.coeFn_toLp volume g).symm

theorem identify {f : Vec → ℂ} (h : MemLp f 2 unitMeasure) (p : Rapid (coeff f)) :
    synthesis (coeff f) =ᵐ[unitMeasure] f := by
  have e := (uniform_coe h p).trans (on_torus h)
  filter_upwards [wrap_preserves.quasiMeasurePreserving.ae e,unwrap_wrap] with x g a
  change unwrap (wrap x) = x at a
  change uniformSum _ (wrap x) = f (unwrap (wrap x)) at g
  rwa [uniform_eval p,a] at g

#print axioms XuGap.MagneticGrid.Regularity.coeff
#print axioms XuGap.MagneticGrid.Regularity.toTorus
#print axioms XuGap.MagneticGrid.Regularity.on_torus
#print axioms XuGap.MagneticGrid.Regularity.torus_coeff
#print axioms XuGap.MagneticGrid.Regularity.uniformSum
#print axioms XuGap.MagneticGrid.Regularity.uniform_series
#print axioms XuGap.MagneticGrid.Regularity.uniform_eval
#print axioms XuGap.MagneticGrid.Regularity.uniform_coe
#print axioms XuGap.MagneticGrid.Regularity.identify

end XuGap.MagneticGrid.Regularity
