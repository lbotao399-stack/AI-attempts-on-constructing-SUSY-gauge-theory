import XuGap.EnergyBlocks
import XuGap.SmoothDomain
import Mathlib.Analysis.PSeries

/-! Construct a rapid field on the true spectral smooth domain from
bounded finite-input-band maps and their actual uniform output powers.
No original global graph locality or chosen field map is assumed. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure ActualRapidBandMap (R : UnitResolution H) where
  column : ℕ → H →L[ℂ] H
  size : ∃ C : ℝ, ∃ m : ℕ, 0 ≤ C ∧ ∀ k, ‖column k‖ ≤ C*(1+(k:ℝ))^m
  rapid : ∀ p : ℕ, ∃ C : ℝ, ∃ m : ℕ, 0 ≤ C ∧ ∀ (j k : ℕ) (v : H),
    (1+(j:ℝ))^p * ‖R.band j (column k v)‖ ≤ C*(1+(k:ℝ))^m*‖v‖

variable (R : UnitResolution H) (A : ActualRapidBandMap R)

theorem ActualRapidBandMap.series_summable (x : R.smooth) :
    Summable (fun k => A.column k (R.band k x)) := by
  obtain ⟨C,m,hC,hbound⟩ := A.size
  obtain ⟨B,hB⟩ := x.property (m+2)
  have hB0 : 0 ≤ B := (by positivity : 0 ≤ (1+((0:ℕ):ℝ))^(m+2)*‖R.band 0 x‖).trans (hB 0)
  have hsum : Summable (fun k : ℕ => C*B*(1/(1+(k:ℝ))^2)) := by
    have h : Summable (fun k : ℕ => 1 / ((k:ℝ)+1)^2) := by
      simpa [Nat.cast_add] using (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))
    exact (h.mul_left (C*B)).congr (fun k => by rw [add_comm (k:ℝ)])
  apply Summable.of_norm_bounded _ hsum
  intro k
  calc
    ‖A.column k (R.band k x)‖ ≤ (C*(1+(k:ℝ))^m)*‖R.band k x‖ := by
      exact (A.column k).le_of_opNorm_le (hbound k) _
    _ ≤ C*B*(1/(1+(k:ℝ))^2) := by
      have hk : 0 < (1+(k:ℝ))^2 := by positivity
      rw [mul_one_div,le_div_iff₀ hk]
      have h := mul_le_mul_of_nonneg_left (hB k) hC
      rw [pow_add] at h
      convert h using 1; ring

def ActualRapidBandMap.value (x : R.smooth) : H :=
  ∑' k, A.column k (R.band k x)

theorem ActualRapidBandMap.value_tendsto (x : R.smooth) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, A.column k (R.band k x)) atTop (𝓝 (A.value R x)) :=
  (A.series_summable R x).hasSum.tendsto_sum_nat

theorem ActualRapidBandMap.value_smooth (x : R.smooth) : A.value R x ∈ R.smooth := by
  intro p
  obtain ⟨C,m,hC,hbound⟩ := A.rapid p
  obtain ⟨B,hB⟩ := x.property (m+2)
  have hB0 : 0 ≤ B := (by positivity : 0 ≤ (1+((0:ℕ):ℝ))^(m+2)*‖R.band 0 x‖).trans (hB 0)
  refine ⟨2*(C*B),fun j => ?_⟩
  have ht := ((R.band j).continuous.continuousAt.tendsto.comp (A.value_tendsto R x)).norm.const_mul ((1+(j:ℝ))^p)
  apply le_of_tendsto ht
  exact Eventually.of_forall fun n => by
    change (1+(j:ℝ))^p*‖R.band j (∑ k ∈ Finset.range n, A.column k (R.band k x))‖ ≤ _
    rw [map_sum]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum fun k _ => ?_).trans (band_series (mul_nonneg hC hB0) n)
    refine (hbound j k (R.band k x)).trans ?_
    have hk : 0 < (1+(k:ℝ))^2 := by positivity
    rw [mul_one_div,le_div_iff₀ hk]
    have h := mul_le_mul_of_nonneg_left (hB k) hC
    rw [pow_add] at h
    convert h using 1; ring

def ActualRapidBandMap.linear : Module.End ℂ R.smooth where
  toFun x := ⟨A.value R x,A.value_smooth R x⟩
  map_add' x y := by
    apply Subtype.ext
    change (∑' k, A.column k (R.band k (x+y : R.smooth))) =
      (∑' k, A.column k (R.band k x)) + ∑' k, A.column k (R.band k y)
    simp only [Submodule.coe_add,map_add]
    exact (A.series_summable R x).tsum_add (A.series_summable R y)
  map_smul' c x := by
    apply Subtype.ext
    change (∑' k, A.column k (R.band k (c • x : R.smooth))) = c • ∑' k, A.column k (R.band k x)
    simp only [Submodule.coe_smul,map_smul]
    exact (A.series_summable R x).tsum_const_smul c

omit [CompleteSpace H] in
theorem ActualRapidBandMap.value_on_band (k : ℕ) (v : H) :
    A.value R ⟨R.band k v,R.band_smooth k v⟩ = A.column k (R.band k v) := by
  unfold ActualRapidBandMap.value
  rw [tsum_eq_single k]
  · rw [R.diagonal,if_pos rfl]
  · intro j hj
    rw [R.diagonal,if_neg hj,map_zero]

#print axioms XuGap.ActualRapidBandMap.series_summable
#print axioms XuGap.ActualRapidBandMap.value_tendsto
#print axioms XuGap.ActualRapidBandMap.value_smooth
#print axioms XuGap.ActualRapidBandMap.value_on_band
end XuGap
