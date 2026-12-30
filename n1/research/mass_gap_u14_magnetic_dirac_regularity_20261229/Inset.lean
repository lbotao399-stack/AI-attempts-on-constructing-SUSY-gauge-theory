import Regularity.LocalProfile

/-!
# Interior disks with center-independent size even at seams and corners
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


open Real
variable {δ : ℝ} {a x y : Vec}

def inset (a : Vec) (δ : ℝ) : Vec := fun i => (1-δ/32)*a i+δ/64

def coreScale (δ : ℝ) := δ^2/32768

theorem core_pos (p : 0 < δ) : 0 < coreScale δ := by unfold coreScale; positivity

theorem core_small (p : 0 < δ) (m : δ < 1/2) : coreScale δ ≤ 1 := by
  unfold coreScale
  nlinarith

theorem inset_range (p : 0 < δ) (m : δ < 1/2) (b : a ∈ box) (i : Fin 4) :
    δ/64 ≤ inset a δ i ∧ inset a δ i ≤ 1-δ/64 := by
  have u : (0:ℝ) ≤ a i := b.1 i
  have v : a i ≤ 1 := b.2 i
  have t : 0 ≤ 1-δ/32 := by linarith
  unfold inset
  constructor
  · exact le_add_of_nonneg_left (mul_nonneg t u)
  nlinarith [mul_le_mul_of_nonneg_left v t]

theorem inset_box (p : 0 < δ) (m : δ < 1/2) (b : a ∈ box) : inset a δ ∈ box := by
  constructor
  · intro i
    exact le_trans (by change (0:ℝ) ≤ δ/64;positivity) (inset_range p m b i).1
  intro i
  exact le_trans (inset_range p m b i).2 (by change 1-δ/64 ≤ (1:ℝ);linarith)

theorem inset_dist (p : 0 < δ) (b : a ∈ box) : dist (inset a δ) a ≤ δ/64 := by
  rw [dist_pi_le_iff (by positivity : 0 ≤ δ/64)]
  intro i
  have u : (0:ℝ) ≤ a i := b.1 i
  have v : a i ≤ 1 := b.2 i
  rw [Real.dist_eq,inset,abs_le]
  constructor <;> nlinarith

theorem core_dist (p : 0 < δ) (h : y ∈ disk (inset a δ) (coreScale δ)) :
    dist y (inset a δ) ≤ δ/128 := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (rad_below _ _).trans ((show radSq (inset a δ) y ≤ 2*coreScale δ from h).trans_eq ?_)
  rw [coreScale]
  ring

theorem inset_cell (p : 0 < δ) (m : δ < 1/2) (b : a ∈ box) :
    disk (inset a δ) (coreScale δ) ⊆ unitCell := by
  intro y h i _
  have t := (dist_pi_le_iff (by positivity : 0 ≤ δ/128)).mp (core_dist p h) i
  rw [Real.dist_eq,abs_le] at t
  have u := inset_range p m b i
  exact ⟨by linarith,by linarith⟩

theorem inset_near (p : 0 < δ) (b : a ∈ box)
    (h : y ∈ disk (inset a δ) (coreScale δ)) : dist y a ≤ δ/32 :=
  (dist_triangle _ (inset a δ) _).trans ((add_le_add (core_dist p h)
    (inset_dist p b)).trans (by linarith))

#print axioms XuGap.MagneticGrid.Regularity.inset
#print axioms XuGap.MagneticGrid.Regularity.coreScale
#print axioms XuGap.MagneticGrid.Regularity.core_pos
#print axioms XuGap.MagneticGrid.Regularity.core_small
#print axioms XuGap.MagneticGrid.Regularity.inset_range
#print axioms XuGap.MagneticGrid.Regularity.inset_box
#print axioms XuGap.MagneticGrid.Regularity.inset_dist
#print axioms XuGap.MagneticGrid.Regularity.core_dist
#print axioms XuGap.MagneticGrid.Regularity.inset_cell
#print axioms XuGap.MagneticGrid.Regularity.inset_near

end XuGap.MagneticGrid.Regularity
