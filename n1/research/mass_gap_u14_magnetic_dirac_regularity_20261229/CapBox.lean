import Regularity.PositiveFamily
import Regularity.Resolution

/-!
# A uniform lower bound for smooth moving centers including at seams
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

def asProfile {f : Vec → ℝ} (p : Continuous f) : C(UnitBox,ℝ) :=
  ⟨fun y => f y,p.comp continuous_subtype_val⟩

def capBox (a : Vec) (δ : ℝ) := asProfile (cap_smooth a δ).continuous

theorem capBox_small (a : Vec) (δ : ℝ) : ‖capBox a δ‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr ?_
  intro y
  change ‖cap a δ y‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg (cap_bounds _ _ _).1]
  exact (cap_bounds _ _ _).2

theorem capBox_disk (p : 0 < δ) (m : δ < 1/2) (h : a ∈ box) :
    diskProfile (capBox a δ) 1 (coreScale δ) := by
  refine ⟨fun _ _ => (cap_bounds _ _ _).1,zero_lt_one,core_pos p,core_small p m,
    inset a δ,inset_box p m h,inset_cell p m h,?_⟩
  intro y hy
  let z : UnitBox := ⟨y,in_box (inset_cell p m h hy)⟩
  have eq : boxClip y = z := clip_fixes z
  rw [eq]
  exact (cap_plateau p (inset_near p h hy)).symm.le

theorem capBox_resolves : ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, ∀ a : Vec, ∀ δ : ℝ, 0 < δ →
    resolves n (capBox a δ) (oscillation D δ n) := by
  obtain ⟨D,d,t⟩ := cap_change
  refine ⟨D,d,fun n a δ p x y q => ?_⟩
  exact (t a x y δ p).trans (mul_le_mul_of_nonneg_left q (by positivity))

theorem cap_power : ∃ c : ℝ, ∃ M : ℕ, 0 < c ∧ 0 < M ∧
    ∀ a ∈ box, ∀ b ∈ box, ∀ δ : ℝ, 0 < δ → δ < 1/2 →
      commonLower (capBox a δ) (capBox b δ) (c*δ^M) := by
  obtain ⟨α,M,e,r,t⟩ := power_pair
  refine ⟨α/(32768^2)^M,4*M,by positivity,Nat.mul_pos (by decide) r,?_⟩
  intro a ha b hb δ p m
  have g := t _ _ _ _ _ _ (capBox_disk p m ha) (capBox_disk p m hb)
  have f : α*1*1*(coreScale δ*coreScale δ)^M =
      α/(32768^2)^M*δ^(4*M) := by
    rw [coreScale,←sq,div_pow,←pow_mul,div_pow,←pow_mul]
    ring
  rwa [f] at g

#print axioms XuGap.MagneticGrid.Regularity.asProfile
#print axioms XuGap.MagneticGrid.Regularity.capBox
#print axioms XuGap.MagneticGrid.Regularity.capBox_small
#print axioms XuGap.MagneticGrid.Regularity.capBox_disk
#print axioms XuGap.MagneticGrid.Regularity.capBox_resolves
#print axioms XuGap.MagneticGrid.Regularity.cap_power

end XuGap.MagneticGrid.Regularity
