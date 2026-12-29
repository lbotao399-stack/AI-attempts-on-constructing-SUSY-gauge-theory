import ObserverDiagonal
import XuGap.Sprint07PhysicalObserver

/-! Use the native eigenbasis and the original uncut Gram normalization.
The two ends of the interval are squared energies, left closed and right open. -/

noncomputable section
open Finset Module XuGap.ActualFiniteSU2OverlapU01 XuGap.Sprint07 XuGap.Sprint07.Actual
namespace XuGap.ObserverRank
set_option maxHeartbeats 1600000

variable {n : ℕ} [NeZero n] (U : Config n) (q τ : ℝ)

/-- Orthogonal cut, including the empty interval when τ ≤ q. -/
def band : Fine n →ₗ[ℂ] Fine n :=
  mask U q - (mask U τ).comp (mask U q)

theorem band_coordinate (x : Fine n) (i : Slot n) :
    (basis U).repr (band U q τ x) i =
      if q ≤ energy U i ∧ energy U i < τ then (basis U).repr x i else 0 := by
  simp only [band,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,PiLp.sub_apply,
    mask,regular_coord]
  by_cases hl : q ≤ energy U i <;> by_cases hh : τ ≤ energy U i <;>
    simp [hl,hh,not_lt.mpr,lt_of_not_ge]

theorem band_regular {x : Fine n} (hx : x ∈ LinearMap.range (band U q τ)) :
    mask U q x = x := by
  obtain ⟨y,rfl⟩ := hx
  apply (basis U).repr.injective
  apply PiLp.ext
  intro i
  rw [mask,regular_coord,band_coordinate]
  by_cases h : q ≤ energy U i <;> simp [h]

theorem strict_band {x : Fine n} (hx : x ∈ LinearMap.range (band U q τ)) (hn : x ≠ 0) :
    ‖dirac U x‖^2 < τ * ‖x‖^2 := by
  have he (i) (h : (basis U).repr x i ≠ 0) : energy U i < τ := by
    obtain ⟨y,hy⟩ := hx
    rw [← hy,band_coordinate] at h
    split at h
    · exact ‹_ ∧ _›.2
    · contradiction
  rw [kinetic_sum (basis U) (energy U) _ (native_eigen U),← parseval (basis U) x,mul_sum]
  apply sum_lt_sum
  · intro i _
    by_cases h : (basis U).repr x i = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_right (he i h).le (sq_nonneg _)
  · have hn' : ∃ i, (basis U).repr x i ≠ 0 := by
      by_contra! h
      apply hn
      apply (basis U).repr.injective
      rw [map_zero]
      exact PiLp.ext h
    obtain ⟨i,hi⟩ := hn'
    exact ⟨i,mem_univ i,mul_lt_mul_of_pos_right (he i hi) (sq_pos_of_ne_zero
      (norm_ne_zero_iff.mpr hi))⟩

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [FiniteDimensional ℂ Y] (B : Fine n →ₗ[ℂ] Y)

theorem hidden_dimension (h : HiddenGap U B q τ) :
    finrank ℂ (LinearMap.range (band U q τ)) ≤ finrank ℂ Y := by
  let V := LinearMap.range (band U q τ)
  apply LinearMap.finrank_le_finrank_of_injective (f := B.comp V.subtype)
  intro x y hxy
  have hz : B (x.val - y.val) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact hxy
  have hm : x.val - y.val ∈ V := V.sub_mem x.property y.property
  have hge := h _ (band_regular U q τ hm) ((normalized_zero_iff B _).mpr hz)
  apply Subtype.ext
  apply sub_eq_zero.mp
  by_contra hn
  exact not_le.mpr (strict_band U q τ hm hn) hge

variable {ι : Type*} [Fintype ι] (L : Fine n →ₗ[ℂ] EuclideanSpace ℂ ι)
  (x : ι → Fine n)

def columns (L : Fine n →ₗ[ℂ] EuclideanSpace ℂ ι) (x : ι → Fine n) :=
  fun i => L (x i)

def restricted := columns L (fun i => band U q τ (x i))

theorem band_test {u : ℝ} (hu : 0 ≤ u) {r : ℝ}
    (hr : (finrank ℂ ((LinearMap.range (band U q τ)).map L) : ℝ) ≤ r) :
    2*u * (diagonal (columns L x) - error (columns L x) (restricted U q τ L x)) ≤
      square (columns L x) + u^2 * r := by
  have hm (i) : restricted U q τ L x i ∈ (LinearMap.range (band U q τ)).map L :=
    ⟨band U q τ (x i),⟨x i,rfl⟩,rfl⟩
  exact (diagonal_test _ _ _ hm hu).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr (sq_nonneg u)))

theorem hidden_test {u : ℝ} (hu : 0 ≤ u) (h : HiddenGap U B q τ) :
    2*u * (diagonal (columns L x) - error (columns L x) (restricted U q τ L x)) ≤
      square (columns L x) + u^2 * finrank ℂ Y := by
  apply band_test U q τ L x hu
  exact_mod_cast (Submodule.finrank_map_le L _).trans (hidden_dimension U q τ B h)

theorem unconditional_test {u : ℝ} (hu : 0 ≤ u) :
    2*u * (diagonal (columns L x) - error (columns L x) (restricted U q τ L x)) ≤
      square (columns L x) + u^2 * Fintype.card ι := by
  apply band_test U q τ L x hu
  have h := ((LinearMap.range (band U q τ)).map L).finrank_le
  rw [finrank_euclideanSpace] at h
  exact_mod_cast h

#print axioms XuGap.ObserverRank.band_coordinate
#print axioms XuGap.ObserverRank.band_regular
#print axioms XuGap.ObserverRank.strict_band
#print axioms XuGap.ObserverRank.hidden_dimension
#print axioms XuGap.ObserverRank.band_test
#print axioms XuGap.ObserverRank.hidden_test
#print axioms XuGap.ObserverRank.unconditional_test

end XuGap.ObserverRank
