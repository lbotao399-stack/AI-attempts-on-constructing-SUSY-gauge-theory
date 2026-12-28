import LocalBounds.SpectralLink
import LocalBounds.Windows

/-!
# Closed low cut and half-open output intervals for the lift

The lowest interval contains both zero and its upper endpoint. Every
later interval is open on the left, closed on the right. This makes
the column sum telescope exactly to the same physical closed cutoff.
-/
noncomputable section
open Filter Topology Set MeasureTheory Classical
open scoped InnerProductSpace
namespace XuGap
open Compose Spectral

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace X] {ν : Measure X} (S : Model H ν) {E : ℝ}

def Compose.roof (E : ℝ) (j : ℕ) := (1 + (j:ℝ)) * E

theorem Compose.roof_low (hE : 0 < E) (j : ℕ) : E ≤ roof E j :=
  le_mul_of_one_le_left hE.le (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem Compose.roof_next (hE : 0 < E) (j : ℕ) : roof E j ≤ roof E (j+1) := by
  unfold roof
  exact mul_le_mul_of_nonneg_right (by simp) hE.le

theorem Compose.roof_top (hE : 0 < E) : Tendsto (roof E) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (a / E))] with j hj
  exact (div_le_iff₀ hE).mp (le_trans hj (le_add_of_nonneg_left zero_le_one))

private def pieceSet (E : ℝ) : ℕ → Set Four
  | 0 => Spectral.low E
  | j+1 => Spectral.low (roof E (j+1)) \ Spectral.low (roof E j)

private theorem low_borel (r : ℝ) : MeasurableSet (Spectral.low r) :=
  measurableSet_le measurable_fst measurable_const

private theorem piece_borel (E : ℝ) (j : ℕ) : MeasurableSet (pieceSet E j) := by
  cases j with
  | zero => exact low_borel _
  | succ j => exact (low_borel _).diff (low_borel _)

private theorem piece_bounds {j : ℕ} {p : Four}
    (hp : p ∈ pieceSet E j) (hn : 0 ≤ p.1) : j * E ≤ p.1 ∧ p.1 ≤ roof E j := by
  cases j with
  | zero => simpa [roof] using And.intro hn (show p.1 ≤ E from hp)
  | succ j =>
    refine ⟨?_,hp.1⟩
    simpa [roof,add_comm] using (lt_of_not_ge (show ¬ p.1 ≤ roof E j from hp.2)).le

def Compose.pieceQ (E : ℝ) (j : ℕ) : Op H := S.proj (pieceSet E j)

theorem Compose.slice_zero (E : ℝ) : pieceQ S E 0 = S.P E := rfl

theorem Compose.slice_next (hE : 0 < E) (j : ℕ) :
    pieceQ S E (j+1) = S.P (roof E (j+1)) - S.P (roof E j) :=
  (S.interval (roof_next hE j)).symm

theorem Compose.slice_contract (E : ℝ) (j : ℕ) : ‖pieceQ S E j‖ ≤ 1 :=
  S.contract (piece_borel E j)

theorem Compose.slice_square (E : ℝ) (j : ℕ) :
    pieceQ S E j * pieceQ S E j = pieceQ S E j := by
  ext v
  exact S.nested (piece_borel E j) (piece_borel E j) (subset_refl _) v

theorem Compose.slice_low (E : ℝ) (j : ℕ) :
    pieceQ S E j * S.P (roof E j) = pieceQ S E j := by
  ext v
  refine S.nested (piece_borel E j) (low_borel _) ?_ v
  cases j with
  | zero => simp [pieceSet,roof]
  | succ j => exact fun _ hp => hp.1

theorem Compose.slice_energy (E : ℝ) (j : ℕ) (b : ℝ) :
    Commute (pieceQ S E j) (S.HP b) := by
  ext v
  simp only [ContinuousLinearMap.mul_apply,pieceQ]
  apply S.W.injective
  apply Lp.ext
  filter_upwards [S.proj_apply (piece_borel E j) (S.HP b v),S.HP_apply b v,
    S.HP_apply b (S.proj (pieceSet E j) v),S.P_apply b (S.proj (pieceSet E j) v),
    S.P_apply b v,S.proj_apply (piece_borel E j) v] with a h l m r k n
  rw [h,l,m,r,n,k]
  split_ifs <;> simp

def Compose.slice_generator (E : ℝ) (j : ℕ) : Op H :=
  (↑(E⁻¹) : ℂ) • (S.HP (roof E j) * pieceQ S E j) +
    (Spectral.midpoint j : ℂ) • ((1 : Op H) - pieceQ S E j)

theorem Compose.slice_left (E : ℝ) (j : ℕ) :
    slice_generator S E j * pieceQ S E j =
    (↑(E⁻¹) : ℂ) • (pieceQ S E j * S.HP (roof E j)) := by
  rw [slice_generator,add_mul,smul_mul_assoc,smul_mul_assoc,sub_mul,one_mul,mul_assoc,
    slice_square,sub_self,smul_zero,add_zero,(slice_energy S E j _).eq]

theorem Compose.slice_right (E : ℝ) (j : ℕ) :
    pieceQ S E j * slice_generator S E j =
    (↑(E⁻¹) : ℂ) • (S.HP (roof E j) * pieceQ S E j) := by
  rw [slice_generator,mul_add,mul_smul_comm,mul_smul_comm,mul_sub,mul_one,
    ← mul_assoc,(slice_energy S E j _).eq,mul_assoc,slice_square,sub_self,smul_zero,add_zero]

private theorem normalized_energy {p : Four} (hE : 0 < E) {j : ℕ}
    (hp : p ∈ pieceSet E j) (hn : 0 ≤ p.1) :
    |E⁻¹ * p.1 - Spectral.midpoint j| ≤ 1/2 := by
  obtain ⟨hl,hu⟩ := piece_bounds hp hn
  have hl' : (j:ℝ) ≤ E⁻¹ * p.1 := by rw [← div_eq_inv_mul]; exact (le_div_iff₀ hE).mpr hl
  have hu' : E⁻¹ * p.1 ≤ 1 + (j:ℝ) := by rw [← div_eq_inv_mul]; exact (div_le_iff₀ hE).mpr hu
  unfold Spectral.midpoint
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Compose.slice_unit (hE : 0 < E) (j : ℕ) : UnitInterval (slice_generator S E j) j := by
  let Q := pieceQ S E j
  let A := S.HP (roof E j)
  let c := (Spectral.midpoint j : ℂ)
  let k := (↑(E⁻¹) : ℂ)
  have h : slice_generator S E j - c • (1 : Op H) = k • (A * Q) - c • Q := by
    change k • (A * Q) + c • (1 - Q) - c • 1 = _
    rw [smul_sub]
    abel
  change ‖slice_generator S E j - c • (1 : Op H)‖ ≤ _
  rw [h]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  suffices he : ∀ᵐ a ∂ν, ‖S.W ((k • (A * Q) - c • Q : Op H) v) a‖ ≤ 1/2 * ‖S.W v a‖ by
    simpa only [S.W.norm_map] using Lp.norm_le_mul_norm_of_ae_le_mul he
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,map_sub,map_smul,map_smul]
  filter_upwards [Lp.coeFn_sub (k • S.W (A (Q v))) (c • S.W (Q v)),
    Lp.coeFn_smul k (S.W (A (Q v))),Lp.coeFn_smul c (S.W (Q v)),
    S.HP_apply (roof E j) (Q v),S.P_apply (roof E j) (Q v),
    S.proj_apply (piece_borel E j) v,S.positive] with a hs hk hc ham hP hQ hn
  change S.W (A (Q v)) a = _ at ham
  change S.W (Q v) a = _ at hQ
  rw [hs,Pi.sub_apply,hk,hc,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,ham,hP,hQ]
  by_cases hp : S.k a ∈ pieceSet E j
  · rw [if_pos hp,if_pos (piece_bounds hp hn).2,← mul_assoc,← sub_mul,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold k c
    rw [← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact normalized_energy hE hp hn
  · simp [hp]

#print axioms XuGap.Compose.roof_low
#print axioms XuGap.Compose.roof_next
#print axioms XuGap.Compose.roof_top
#print axioms XuGap.Compose.slice_zero
#print axioms XuGap.Compose.slice_next
#print axioms XuGap.Compose.slice_contract
#print axioms XuGap.Compose.slice_square
#print axioms XuGap.Compose.slice_low
#print axioms XuGap.Compose.slice_energy
#print axioms XuGap.Compose.slice_left
#print axioms XuGap.Compose.slice_right
#print axioms XuGap.Compose.slice_unit
end XuGap
