import AnnularSeed

/-!
# Only a coinitial set of Laurent exponents is needed for each fixed reading
-/
noncomputable section
open Filter Topology Set
open scoped Classical
namespace XuGap.AnnularTransfer
open NativeSchwartz

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000

variable {I V : Type} [AddCommGroup V] [Module ℂ V]
    {P₀ : Separated I V} {A₀ : SiteData I V} {s : ℕ → ℝ}

def Sparse (P₀ : Separated I V) (A₀ : SiteData I V) (s : ℕ → ℝ) : Prop :=
  ∀ (k : ℤ) (h : AnnularShape) (v O : V), ∃ j : ℤ, j ≤ k ∧ Coefficients P₀ s
    (fun n i => (s n : ℂ)^j * annularMeasurement A₀ s O h v n i)

theorem raise_power (hs : Tendsto s atTop (𝓝 0)) (pos : ∀ n, 0 < s n)
    (x : ℕ → I → ℂ) {j k : ℤ} (le : j ≤ k)
    (a : Coefficients P₀ s (fun n i => (s n : ℂ)^j * x n i)) :
    Coefficients P₀ s (fun n i => (s n : ℂ)^k * x n i) := by
  let d := (k-j).toNat
  have eq : (d : ℤ) + j = k := by unfold d; omega
  have bd : ∀ᶠ n in atTop, ‖(s n : ℂ)^d‖ ≤ (1 : ℝ) := by
    filter_upwards [hs.eventually (gt_mem_nhds zero_lt_one)] with n lt
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pos n)]
    exact pow_le_one₀ (pos n).le lt.le
  have b := fits_bounded (from_coefficients a) (fun n => (s n : ℂ)^d) 1 zero_le_one bd
  have rewrite : (fun n => (s n : ℂ)^d • fun i => (s n : ℂ)^j * x n i) =
      (fun n i => (s n : ℂ)^k * x n i) := by
    funext n i
    have ne : (s n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos n).ne'
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ ne, eq]
  exact to_coefficients (rewrite ▸ b)

theorem sparse_iff (P₀ : Separated I V) (A₀ : SiteData I V) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 0)) (pos : ∀ n, 0 < s n) :
    Sparse P₀ A₀ s ↔ SeedBound P₀ A₀ s := by
  constructor
  · intro p k h v O
    obtain ⟨j,le,b⟩ := p k h v O
    exact raise_power hs pos (annularMeasurement A₀ s O h v) le b
  · exact fun a k h v O => ⟨k,le_rfl,a k h v O⟩

#print axioms XuGap.AnnularTransfer.Sparse
#print axioms XuGap.AnnularTransfer.raise_power
#print axioms XuGap.AnnularTransfer.sparse_iff
end XuGap.AnnularTransfer
