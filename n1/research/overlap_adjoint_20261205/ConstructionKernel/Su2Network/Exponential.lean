import Su2Network.Orientation

/-! Absolute row estimates for the exponential chart, including every repeated label. -/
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

theorem color_entry (A : ColorM) (i j : Fin 3) : ‖A i j‖ ≤ ‖A‖ := by
  let e := EuclideanSpace.single j (1:ℂ)
  have h := Matrix.l2_opNorm_mulVec A e
  have h₁ := (PiLp.norm_apply_le ((EuclideanSpace.equiv _ ℂ).symm (A *ᵥ e)) i).trans h
  change ‖(A *ᵥ Pi.single j (1:ℂ)) i‖ ≤ ‖A‖ * ‖EuclideanSpace.single j (1:ℂ)‖ at h₁
  simpa [Matrix.mulVec_single] using h₁

theorem exp_tail (A : ColorM) :
    HasSum (fun k : ℕ => ((↑(k+1).factorial:ℂ)⁻¹ • A^(k+1))) (NormedSpace.exp ℂ A - 1) := by
  simpa using (hasSum_nat_add_iff' 1).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) A)

theorem coefficient_le (k : ℕ) : ‖(↑k.factorial:ℂ)⁻¹‖ ≤ 1 := by
  rw [norm_inv,Complex.norm_natCast]
  apply inv_le_one_of_one_le₀
  exact_mod_cast Nat.factorial_pos k

theorem small_sum (b : ℝ) :
    HasSum (fun k : ℕ => b * (1/2:ℝ)^k) (2*b) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ)<1)).mul_left b
  norm_num at h
  rwa [mul_comm]

theorem exp_small (A : ColorM) {b : ℝ} (ha : ‖A‖ ≤ b) (hs : b ≤ 1/2) :
    ‖NormedSpace.exp ℂ A - 1‖ ≤ 2*b := by
  apply (exp_tail A).norm_le_of_bounded (small_sum b)
  intro k
  rw [norm_smul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (coefficient_le (k+1))).trans
  apply (norm_pow_le _ _).trans
  rw [pow_succ']
  exact mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg _) (ha.trans hs) k)
    (by positivity) ((norm_nonneg _).trans ha)

variable [NeZero n] {d : Window}

def color (x : Site n) (_ : Fin 3) := x
def chargeRate (s : ℝ) := 9 * Real.exp s

theorem from_color (d : Window) (x : Site n) (A : ColorM) (ha : ‖A‖ ≤ 1) :
    Rows d (color x) (color x) (fun _ => A) 3 := by
  refine ⟨fun _ _ => 1,fun i j => (located d x _).mono ((color_entry A i j).trans ha),?_⟩
  intro i
  simp

theorem rotation_rows (d : Window) (e : Link n) :
    Rows d (color e.1) (color e.1) (fun u => rotations u e)
      (chargeRate d.rate * d.radius) := by
  have hr := d.radius_pos
  have h (k : Fin 3) : Rows d (color e.1) (color e.1)
      (fun u => u (e,k) • generator k) (3 * (d.radius * Real.exp d.rate)) := by
    refine ⟨fun _ _ => d.radius * Real.exp d.rate,?_,fun _ => by simp⟩
    intro i j
    apply ((single d e.1 e.1 [(e,k)] (generator k i j)).congr ?_).mono
    · simp only [price,List.length_cons,List.length_nil,walk,length_self,Nat.cast_zero,
        zero_add,add_zero,Nat.cast_one,mul_one,pow_one]
      gcongr
      exact mul_le_of_le_one_left hr.le ((color_entry _ _ _).trans (generator_norm _))
    intro u _
    simp [monomial,mul_comm]
  apply (Rows.finite h).mono
  simp [chargeRate]
  exact le_of_eq (by ring)

end XuGap.Su2Construction.Network
end
