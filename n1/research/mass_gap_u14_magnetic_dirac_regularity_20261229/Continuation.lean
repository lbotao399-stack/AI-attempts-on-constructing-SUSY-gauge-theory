import Regularity.Propagate
import Regularity.LowerOrder
import Regularity.Operator

/-!
# Weak unique continuation for the original smooth twisted Dirac operator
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


variable {u : Vec → Fiber} {ε : ℝ} {a : Vec} {R : ℝ}

def localize (p : Test u) (a : Vec) (hR : 0 < R) : Trial :=
  let f : ContDiffBump a := ⟨R,R+1,hR,lt_add_one _⟩
  ⟨(f : Vec → ℝ) • u,f.contDiff.smul p.smooth,f.hasCompactSupport.smul_right⟩

theorem localize_near (p : Test u) (hR : 0 < R) {x : Vec} (b : x ∈ region a R) :
    (localize p a hR).val =ᶠ[𝓝 x] u := by
  let f : ContDiffBump a := ⟨R,R+1,hR,lt_add_one _⟩
  have t : x ∈ Metric.ball a f.rIn := region_ball hR b
  filter_upwards [f.eventuallyEq_one_of_mem_ball t] with y h
  change f y • u y = u y
  rw [h,Pi.one_apply,one_smul]

theorem localize_zero (p : Test u) (hR : 0 < R) (a : Vec) (x : Vec) (z : u x = 0) :
    (localize p a hR).val x = 0 := by
  let f : ContDiffBump a := ⟨R,R+1,hR,lt_add_one _⟩
  change f x • u x = 0
  rw [z,smul_zero]

theorem Test.continue_ball (p : Test u) (h : D ε u = 0) {r : ℝ} (hr : 0 < r)
    (zero : ∀ x, dist x a < r → u x = 0) (y : Vec) : u y = 0 := by
  obtain ⟨R,hR,hy⟩ := region_large a y
  obtain ⟨C,hC,b⟩ := flat_bound p h a (isCompact_closedBall a R)
  let v := localize p a hR
  have e (x) (hx : x ∈ region a R) : v.val =ᶠ[𝓝 x] u := localize_near p hR hx
  have t (x) (hx : x ∈ region a R) :
      ‖(imageD a v).val x‖^2 ≤ C * ‖v.val x‖^2 := by
    have g : flatD v.val x = flatD u x := by rw [flatD,flatD,(e x hx).fderiv_eq]
    rw [image_eq,g,(e x hx).eq_of_nhds]
    exact b x (Metric.mem_closedBall.mpr (region_ball hR hx).le)
  rw [←(e y hy).eq_of_nhds]
  exact propagate hr hC v (fun x hx => localize_zero p hR a x (zero x hx)) t hy

theorem Test.unique_continuation (p : Test u) (h : harmonic ε u) {Ω : Set Vec}
    (o : IsOpen Ω) (m : Ω.Nonempty) (z : ∀ x ∈ Ω, u x = 0) : u = 0 := by
  obtain ⟨a,ha⟩ := m
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds ha)
  exact funext (p.continue_ball ((harmonic_iff _ _).mp h) hr (a:=a)
    (fun x hx => z x (b hx)))

#print axioms XuGap.MagneticGrid.Regularity.localize
#print axioms XuGap.MagneticGrid.Regularity.localize_near
#print axioms XuGap.MagneticGrid.Regularity.localize_zero
#print axioms XuGap.MagneticGrid.Regularity.Test.continue_ball
#print axioms XuGap.MagneticGrid.Regularity.Test.unique_continuation

end XuGap.MagneticGrid.Regularity
