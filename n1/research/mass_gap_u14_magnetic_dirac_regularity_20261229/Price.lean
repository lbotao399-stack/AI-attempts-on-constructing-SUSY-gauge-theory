import Regularity.CellBound

/-!
# Pay the outer annulus once, before the deformation, center and radius are chosen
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

def outerPrice (L : ℝ) := 2*L^2*(translates.card:ℝ) + 1

theorem outerPrice_pos (L : ℝ) : 0 < outerPrice L := by unfold outerPrice; positivity

structure Estimate (C L : ℝ) (N : ℕ) : Prop where
  lower : 1 ≤ N
  large : 4*outerPrice L + 2*C ≤ (N:ℝ)/4096
  correction : boundedPotential C
  slope : ∀ y ∈ Set.Icc (1:ℝ) 2, |2*y*deriv ramp y| ≤ L

theorem parameters_exist : ∃ C L : ℝ, ∃ N : ℕ, Estimate C L N := by
  obtain ⟨C,_,c⟩ := potential_bound
  obtain ⟨L,_,l⟩ := log_bound
  obtain ⟨N,n⟩ := exists_nat_gt (4096*(4*outerPrice L + 2*C))
  refine ⟨C,L,N+1,Nat.succ_pos _,?_,c,l⟩
  push_cast
  linarith

theorem Estimate.pointwise (e : Estimate C L N) (p : 0 < z) (m : z ≤ 1)
    (b : a ∈ box) (t : ε ∈ Set.Icc (-1:ℝ) 1) (h : Test u) (d : harmonic ε u) (x : Vec) :
    outerPrice L * portion unitCell u x + force a z N (trimmed a h) x ≤
      gainTerm a z N (trimmed a h) x +
        (outerPrice L+2*L^2)*(amplitude z N)^2 * portion (disk a z) u x +
        2*L^2 * portion coverBall u x := by
  have f := solution_force e.correction b t h d z N x
  have g := gain_budget p m e.large a x (trimmed a h)
  have i := mul_le_mul_of_nonneg_left (unweight p m e.lower b h x) (outerPrice_pos L).le
  have j := boundary_bound p m e.slope b h x N
  linarith only [f,g,i,j]

#print axioms XuGap.MagneticGrid.Regularity.outerPrice
#print axioms XuGap.MagneticGrid.Regularity.outerPrice_pos
#print axioms XuGap.MagneticGrid.Regularity.Estimate
#print axioms XuGap.MagneticGrid.Regularity.parameters_exist
#print axioms XuGap.MagneticGrid.Regularity.Estimate.pointwise

end XuGap.MagneticGrid.Regularity
