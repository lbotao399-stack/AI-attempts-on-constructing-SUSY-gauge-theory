import Su2Network.Perturbation

/-! Support counts for sparse blocks keep the spin and color multiplicity twelve in fine units. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {d : Window} {b c : ℝ} {x y : Site n} {F : Chart n → ℂ}

/-- Charge an entry on its literal endpoints even when its series is based at an internal site. -/
theorem reposition [NeZero n] (h : Expands d x x F b) (p q : Site n)
    (hc : (length p x:ℝ) + length x q ≤ c) :
    Expands d p q F (Real.exp (d.rate*c) * b) := by
  apply (h.shift p q).mono
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc d.rate_pos.le)) h.nonneg

variable {I : Type} {X : I → Site n} {Y : Slot l → Site n}
  {A : Chart n → Matrix I (Slot l) ℂ}

theorem fiber_rows (S : I → Finset (Site l)) (hS : ∀ i, ((S i).card:ℝ) ≤ c) (hb : 0 ≤ b)
    (hA : ∀ i j, j.1 ∈ S i → Expands d (X i) (Y j) (fun u => A u i j) b)
    (h0 : ∀ i j, j.1 ∉ S i → ∀ u, A u i j = 0) :
    Rows d X Y A (12*c*b) := by
  classical
  refine ⟨fun i j => if j ∈ fibers (S i) then b else 0,?_,?_⟩
  · intro i j
    dsimp only
    split
    next hj => exact hA i j (in_fiber.mp hj)
    next hj =>
      exact (vanish d (X i) (Y j)).congr fun u _ => (h0 i j (mt in_fiber.mpr hj) u).symm
  intro i
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul,fiber_size,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS i) (by norm_num)) hb

theorem one_fiber (p : I → Site l) (hb : 0 ≤ b)
    (hA : ∀ i j, j.1 = p i → Expands d (X i) (Y j) (fun u => A u i j) b)
    (h0 : ∀ i j, j.1 ≠ p i → ∀ u, A u i j = 0) :
    Rows d X Y A (12*b) := by
  simpa only [mul_one] using fiber_rows (X:=X) (Y:=Y) (A:=A)
    (fun i => {p i}) (c:=1) (fun i => by simp) hb
    (fun i j h => hA i j (Finset.mem_singleton.mp h))
    (fun i j h => h0 i j (mt Finset.mem_singleton.mpr h))

variable [NeZero n]

theorem hop_at (Z : Links n) (μ : Fin 4) (i j : Slot n) :
    hopLink Z μ i j = if j.1 = advance i.1 μ ∧ i.2.1 = j.2.1 then
      spinSeam i.1 μ * Z (i.1,μ) i.2.2 j.2.2 else 0 := by
  simp [hopLink,advancePerm,blockShift,fiberColor,Matrix.kronecker,Matrix.kroneckerMap,
    Matrix.one_apply,ite_and,ite_mul,mul_ite]

end XuGap.Su2Construction.Network
end
