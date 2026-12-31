import ChargeLimit.CommonScale
import ChargeLimit.Variance

/-! Concentration of vacuum coefficients from the averaged matrix
elements of translated vectors. Nothing here requires ergodicity of
the mixture or a mass gap. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace ChargeLimit
variable {S : Type*} [MeasurableSpace S] {P : Measure S}

def meanKernel (P : Measure S) (K : ℕ → ℕ → ℕ → S → ℝ) (n i j : ℕ) :=
  ∫ s, K n i j s ∂P

theorem Clusters.deviation {K : ℕ → ℕ → ℕ → S → ℝ} {x : ℕ → S → ℂ}
    (h : Clusters (meanKernel P K)) (hi : ∀ n i j, Integrable (K n i j) P)
    (hl : ∀ n (I : Finset ℕ), ∀ᵐ s ∂P,
      (I.card:ℝ)^2 * ‖x n s‖^2 ≤ ∑ i ∈ I, ∑ j ∈ I, K n i j s)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, SmallMean P (x n) ε := by
  obtain ⟨I,hI,hs⟩ := h.small hε
  have hp : 0 < (I.card:ℝ)^2 := by have := Finset.card_pos.mpr hI; positivity
  filter_upwards [hs] with n hn
  have hu (i : ℕ) : Integrable (fun s => ∑ j ∈ I, K n i j s) P :=
    integrable_finsetSum _ fun j _ => hi n i j
  refine ⟨fun s => (∑ i ∈ I, ∑ j ∈ I, K n i j s) / (I.card:ℝ)^2,
    (integrable_finsetSum _ (fun i _ => hu i)).div_const _,?_,?_⟩
  · simp only [div_eq_mul_inv,integral_mul_const,integral_finsetSum I (fun i _ => hu i),
      integral_finsetSum I (fun j _ => hi n _ j)]
    rw [← div_eq_mul_inv,div_le_iff₀ hp,mul_comm ε]
    exact hn
  · filter_upwards [hl n I] with s he
    rw [le_div_iff₀ hp,mul_comm]
    exact he

lemma block_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Ω : H} (hu : ‖Ω‖ = 1) {v : ℕ → H} {z : ℂ} (he : ∀ i, ⟪Ω,v i⟫_ℂ = z) (I : Finset ℕ) :
    (I.card:ℝ)^2 * ‖z‖^2 ≤ ∑ i ∈ I, ∑ j ∈ I, (⟪v i,v j⟫_ℂ).re := by
  have hb := norm_inner_le_norm (𝕜:=ℂ) Ω (∑ i ∈ I, v i)
  simp only [hu,one_mul,inner_sum,he,Finset.sum_const,nsmul_eq_mul,norm_mul,
    Complex.norm_natCast] at hb
  have hp := pow_le_pow_left₀ (by positivity) hb 2
  rw [mul_pow,← inner_self_eq_norm_sq (𝕜:=ℂ) (∑ i ∈ I, v i)] at hp
  change _ ≤ (⟪∑ i ∈ I, v i,∑ i ∈ I, v i⟫_ℂ).re at hp
  rw [sum_inner] at hp
  simpa only [inner_sum,Complex.re_sum] using hp

namespace GNS
open Physical

def overlap (m : Word → ℂ) (v : Formal) (a b : X) : ℝ :=
  (gram (entry m) (motion a 1 v) (motion b 1 v)).re

def coefficient (m : Word → ℂ) (v : Formal) : ℂ := gram (entry m) (ket []) v

variable {m : Word → ℂ} (h : InvariantState m)
include h

lemma InvariantState.compare (v : Formal) (a : ℕ → X) (I : Finset ℕ) :
    (I.card:ℝ)^2 * ‖coefficient m v‖^2 ≤ ∑ i ∈ I, ∑ j ∈ I, overlap m v (a i) (a j) := by
  obtain ⟨R⟩ := h.positive.space
  have he (i : ℕ) : ⟪R.embed (ket []),R.embed (motion (a i) 1 v)⟫_ℂ = coefficient m v := by
    rw [R.pairing]
    have hu := R.preserves h.invariant (a i) 1 (ket []) v
    rw [motion_ket,basisMotion] at hu
    exact hu
  simpa only [R.pairing,overlap] using
    block_bound (R.vacuum_unit h.unit) (v:=fun i => R.embed (motion (a i) 1 v)) he I

lemma InvariantState.symmetric (v : Formal) (a b : X) : overlap m v a b = overlap m v b a := by
  obtain ⟨R⟩ := h.positive.space
  rw [overlap,overlap,← R.pairing,← R.pairing]
  exact inner_re_symm (𝕜:=ℂ) (R.embed (motion a 1 v)) (R.embed (motion b 1 v))

end GNS
end ChargeLimit
