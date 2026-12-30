import Regularity.Probe
import Regularity.Joint

/-!
# Smooth local reconstruction in every physical color and spin component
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


abbrev Index := Fin (Module.finrank ℂ Fiber)

def basis : OrthonormalBasis Index ℂ Fiber := stdOrthonormalBasis ℂ Fiber

def strand (a : Vec) (j : Index) := probe a (basis j)

theorem strand_test (a : Vec) (j : Index) : Test (strand a j) := probe_test a (basis j)

def localRead (X : Vec → Fiber) (a x : Vec) :=
  ∑ j, conj (reading X (strand a j) x) • basis j

variable {ε : ℝ} {X v : Vec → Fiber} {x a : Vec}

theorem Weak.smooth_local (h : Weak ε X) (a : Vec) :
    ContDiff ℝ ∞ (localRead X a) := by
  apply ContDiff.sum
  intro i _
  exact smooth_complex
    (Complex.conjCLE.contDiff.comp (h.smooth_reading (strand_test a i))) contDiff_const

theorem local_value (d : dist x a < 1/8) (u : Fiber)
    (q : ∀ j, ⟪u,strand a j x⟫_ℂ = reading X (strand a j) x) :
    localRead X a x = u := by
  refine Eq.trans ?_ (basis.sum_repr u)
  apply Finset.sum_congr rfl
  intro i _
  rw [←q,OrthonormalBasis.repr_apply_apply,strand,probe_near _ d,inner_conj_symm]

theorem Weak.local_pair (h : Weak ε X) (p : Test v) (d : dist x a < 1/8) :
    ⟪localRead X a x,v x⟫_ℂ = reading X v x := by
  have b := ((h.smooth_local a).inner ℂ p.smooth).continuous
  refine equal_near (a:=a) (r:=1/8) (jointly_period X p (strand_test a))
    (h.jointly_ae p (strand_test a)) b (h.smooth_reading p).continuous ?_ d
  rintro y dy ⟨u,r,q⟩
  rw [local_value dy u q,r]

theorem ext_test (x : Vec) (u w : Fiber)
    (q : ∀ v, Test v → ⟪u,v x⟫_ℂ = ⟪w,v x⟫_ℂ) : u = w := by
  apply ext_inner_right ℂ
  intro y
  have r := q _ (probe_test x y)
  rwa [probe_near y (by rw [dist_self]; norm_num : dist x x < 1/8)] at r

#print axioms XuGap.MagneticGrid.Regularity.Index
#print axioms XuGap.MagneticGrid.Regularity.basis
#print axioms XuGap.MagneticGrid.Regularity.strand
#print axioms XuGap.MagneticGrid.Regularity.strand_test
#print axioms XuGap.MagneticGrid.Regularity.localRead
#print axioms XuGap.MagneticGrid.Regularity.Weak.smooth_local
#print axioms XuGap.MagneticGrid.Regularity.local_value
#print axioms XuGap.MagneticGrid.Regularity.Weak.local_pair
#print axioms XuGap.MagneticGrid.Regularity.ext_test

end XuGap.MagneticGrid.Regularity
