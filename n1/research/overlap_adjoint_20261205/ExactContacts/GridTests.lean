import ExactContacts.UniformGrid

/-!
# The finite readings preserve the signal, the prescribed pair and the all-pairs bound
-/

noncomputable section
namespace ExactContacts.Sampling

open MeasureTheory Filter Topology XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure LatticeGap LatticeGap.Xi ExactContacts.Marked MagneticVacuum
variable {P : Programme} {X : Xi.Auxiliary P} {i N d : ℕ} {f g F G : GoT.Test} {q ε : ℝ}
open scoped ComplexOrder
variable {K L : ℕ} {d₀ : ℕ → ℕ → ℕ}

theorem sufficient.mono (h : sufficient X K d₀) (a : L ≤ K) : sufficient X L d₀ :=
  Filter.Eventually.mono h (fun _ w => w.mono fun _ t => (Nat.mul_le_mul_right _ a).trans t)

theorem finite_comparison :
    ∃ K : ℕ, 0 < K ∧ ∀ {P : Programme} (X : Xi.Auxiliary P) (d : ℕ → ℕ → ℕ),
      sufficient X K d →
      Radial.Comparable X (fun i N f g => (finitePair X i N f g (d i N)).re) := by
  obtain ⟨K,k,h⟩ := positive_grid (q:=1/8) (by norm_num) (by norm_num)
  refine ⟨K,k,?_⟩
  intro P X d b f g t
  filter_upwards [P.tr.side_lim.eventually_ge_atTop (2*X.d),b] with i a v
  filter_upwards [running_ceiling X i,h t,v] with N c j y
  have r := (Complex.abs_re_le_norm _).trans (j i a c 0 (d i N) y)
  rw [Complex.sub_re,←norm_re (pair_nonnegative N (aligned_pair X a) t),Nat.add_zero,abs_le] at r
  have z := pow_le_of_le_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)
    (pow_ne_zero 4 (NeZero.ne (X.size N)))
  have e := norm_nonneg (X.pair i N f g)
  have u := mul_le_mul_of_nonneg_right z e
  constructor <;> linarith only [u,e,r]

theorem finite_tests :
    ∃ K : ℕ, 0 < K ∧ ∀ {P : Programme} (X : Xi.Auxiliary P) (d : ℕ → ℕ → ℕ),
      sufficient X K d →
      (∀ᶠ i in atTop, ∀ᶠ N in atTop, 0 < finiteVacuum (X.size N) (d i N) (P.tr.β i N)) ∧
      Radial.PhysicalTests X (fun i N f g => (finitePair X i N f g (d i N)).re) := by
  obtain ⟨K,k,u⟩ := positive_cutoff
  obtain ⟨L,_,v⟩ := finite_comparison
  refine ⟨max K L,k.trans_le (le_max_left _ _),?_⟩
  intro P X d e
  exact ⟨u X d (e.mono (le_max_left _ _)),
    Radial.comparable_tests X _ (v X d (e.mono (le_max_right _ _)))⟩

end ExactContacts.Sampling
