import Partition
import Free

/-! The precise sector-wise leading-coefficient test and a full untwisted
witness. No cohomological nullity input is postulated for another sector. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Polynomial
attribute [local instance] opCStarAlgebra
namespace Actual1655.Spectral

variable {N : Side}

theorem zero_on_support (β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (j : ℕ)
    (hz : ∀ U ∈ tsupport (gaugeDensity β b), coeffAt e j U = 0) :
    (partitionPoly β b e).coeff j = 0 := by
  have eq : weighted β b (coeffAt e j) = fun _ => 0 := by
    funext U
    by_cases h : gaugeDensity β b U = 0
    · simp [weighted,h]
    rw [weighted,hz U (subset_closure (Function.mem_support.mpr h)),mul_zero]
  rw [partition_coeff β b sym n even,eq,integral_zero]

theorem partition_below (β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (k : ℕ)
    (floor : ∀ U ∈ tsupport (gaugeDensity β b), 2*k ≤ kernelDim U 0)
    (j : ℕ) (lt : j < k) : (partitionPoly β b e).coeff j = 0 := by
  apply zero_on_support β b sym n even e j
  intro U hu
  apply coeff_below e U (support_cap β b sym U hu) n even
  unfold zeroPairs
  have := floor U hu
  omega

/-- Exact for any lower bound k on the number of zero-mode pairs.
The witness can lie on the boundary of the gauge support. -/
theorem leading_iff (β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (k : ℕ)
    (floor : ∀ U ∈ tsupport (gaugeDensity β b), 2*k ≤ kernelDim U 0) :
    0 < ((partitionPoly β b e).coeff k).re ↔
      ∃ U ∈ tsupport (gaugeDensity β b), kernelDim U 0 = 2*k := by
  constructor
  · intro pos
    by_contra none
    have zero : (partitionPoly β b e).coeff k = 0 := by
      apply zero_on_support β b sym n even e k
      intro U hu
      have c := support_cap β b sym U hu
      have low := floor U hu
      have ne : kernelDim U 0 ≠ 2*k := fun eq => none ⟨U,hu,eq⟩
      have dimU := nullity U c n even
      exact coeff_below e U c n even k (by omega)
    simp [zero] at pos
  · rintro ⟨U,hu,dimU⟩
    rw [partition_coeff β b sym n even]
    have hn : ∀ V ∈ tsupport (gaugeDensity β b), 0 ≤ (coeffAt e k V).re :=
      fun V hv => (coeff_nonnegative e V (support_cap β b sym V hv) n even k).2
    apply supported_positive β b _ (coeff_cont β b sym n even e k) hn U hu
    have pos := coeff_leading e U (support_cap β b sym U hu) n even
    rw [show zeroPairs U = k by unfold zeroPairs; omega] at pos
    exact pos

/-- For D11 one would additionally supply the sector law q/2 = k + 2j.
This implication contains no identification of k with a flux invariant. -/
theorem sector_parity (β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (k : ℕ)
    (sector : ∀ U ∈ tsupport (gaugeDensity β b), ∃ l : ℕ, kernelDim U 0 = 2*(k+2*l))
    (j : ℕ) (bad : j < k ∨ j % 2 ≠ k % 2) :
    (partitionPoly β b e).coeff j = 0 := by
  apply zero_on_support β b sym n even e j
  intro U hu
  have c := support_cap β b sym U hu
  obtain ⟨l,hl⟩ := sector U hu
  have hd := nullity U c n even
  rcases bad with hj | hj
  · exact coeff_below e U c n even j (by omega)
  · exact coeff_parity e U c n even j (by omega)

theorem massless_iff (β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) :
    0 < (partition β b e 0).re ↔
      ∃ U ∈ tsupport (gaugeDensity β b), kernelDim U 0 = 0 := by
  rw [← partition_eval β b sym n even,← Polynomial.coeff_zero_eq_eval_zero]
  simpa using leading_iff β b sym n even e 0 (by intros; simp)

def untwisted (N : Side) : Faces N := fun _ _ _ => false

theorem identity_support (β : ℝ) (N : Side) :
    (1 : Bkg N) ∈ tsupport (gaugeDensity β (untwisted N)) := by
  rw [gauge_closed_support]
  exact subset_closure (trivial_witness N)

/-- A physical massless finite-volume denominator, using actual AP free modes. -/
theorem untwisted_massless (β : ℝ) (n : ℕ) (even : N.val = 2*n) (e : Order N) :
    (partition β (untwisted N) e 0).im = 0 ∧ 0 < (partition β (untwisted N) e 0).re := by
  have sym : SymmetricFaces (untwisted N) := fun _ _ _ => rfl
  constructor
  · rw [← partition_eval β _ sym n even,← Polynomial.coeff_zero_eq_eval_zero]
    exact (partition_coeff_nonnegative β _ sym n even e 0).1
  · exact (massless_iff β _ sym n even e).mpr ⟨1,identity_support β N,free_dim N⟩

theorem untwisted_interval (β : ℝ) (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (m : ℝ) (hm : 0 ≤ m) (h1 : m ≤ 1) :
    (partition β (untwisted N) e m).im = 0 ∧ 0 < (partition β (untwisted N) e m).re := by
  have sym : SymmetricFaces (untwisted N) := fun _ _ _ => rfl
  rcases hm.eq_or_lt with eq | pos
  · subst m
    simpa using untwisted_massless β n even e
  constructor
  · apply supported_real β _ _ (vacuum_cont β _ sym n even e m)
    exact fun U hu => (vacuum_interval e U (support_cap β _ sym U hu) n even m pos.le h1).1
  · exact partition_positive β _ sym n even e m pos 1 (identity_support β N)

#print axioms zero_on_support
#print axioms partition_below
#print axioms leading_iff
#print axioms sector_parity
#print axioms massless_iff
#print axioms identity_support
#print axioms untwisted_massless
#print axioms untwisted_interval
end Actual1655.Spectral
