import OddCoefficient
import ChargedCompact
import OneTest

/-! The closed-support lower bound and a Cartan upper bound are separate inputs.
The odd trace residue allows the weaker one-line upper bound two. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

theorem above_floor (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (α : Axis → ℝ) (hn : 20 ≤ N.val) (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (floor : ∀ U ∈ tsupport (gaugeDensity β b), 2*1 ≤ kernelDim U 0)
    (upper : chargedCount N l α ≤ 1) :
    partition β b e 0 = 0 ∧
    ((partitionPoly β b e).coeff 1).im = 0 ∧ 0 < ((partitionPoly β b e).coeff 1).re := by
  obtain ⟨z,hz⟩ := to_sheet b l h
  have hs := (recentered_support β b l z hz α).mpr (magnetic_supported β N l α hn)
  refine ⟨?_,(partition_coeff_nonnegative β b h.1 n even e 1).1,?_⟩
  · rw [← partition_eval β b h.1 n even,← Polynomial.coeff_zero_eq_eval_zero]
    exact partition_below β b h.1 n even e 1 floor 0 zero_lt_one
  apply (leading_iff β b h.1 n even e 1 floor).mpr
  refine ⟨_,hs,le_antisymm ?_ (floor _ hs)⟩
  rw [transported_count N l α hn]
  omega

theorem odd_charge_count (β : ℝ) (l : Label) (α : Axis → ℝ) (hn : 20 ≤ N.val)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (law : OddTraceLaw β l e) :
    ∃ j : ℕ, chargedCount N l α = 1+2*j := by
  obtain ⟨j,hj⟩ := odd_sheet_parity β l n even e law _ (magnetic_supported β N l α hn)
  rw [magnetic_count N l α hn] at hj
  exact ⟨j,by omega⟩

theorem odd_minimal_anchor (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (α : Axis → ℝ) (hn : 20 ≤ N.val) (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (law : OddTraceLaw β l e) (upper : chargedCount N l α ≤ 2) :
    (∃ z, changeFaces b z = sheets (form l) ∧
      0 < gaugeDensity β b (recentered N l α z) ∧
      kernelDim (recentered N l α z) 0 = 2 ∧ 0 < (coeffAt e 1 (recentered N l α z)).re) ∧
    partition β b e 0 = 0 ∧
    ((partitionPoly β b e).coeff 1).im = 0 ∧ 0 < ((partitionPoly β b e).coeff 1).re := by
  obtain ⟨j,hj⟩ := odd_charge_count β l α hn n even e law
  have one : chargedCount N l α = 1 := by omega
  obtain ⟨z,hz⟩ := to_sheet b l h
  refine ⟨⟨z,hz,witness_density_pos β _ _ (recentered_witness b l α z hz hn),
    ?_,(magnetic_coeff_one l α hn n even e z).mpr one⟩,?_⟩
  · rw [transported_count N l α hn,one,mul_one]
  exact above_floor β b l h α hn n even e (odd_floor β b l h n even e law) one.le

theorem finite_charge_test (β : ℝ) (l : Label) (α : Axis → ℝ)
    (hn : 20 ≤ N.val) (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (law : OddTraceLaw β l e) (z : Signs N) :
    0 < (coeffAt e 1 (recentered N l α z)).re ↔
      ∃ i : LineSite N,
        ((lineFrame (N:=N) (angle l α) (0,0)).overlap + Matrix.single i i 1).det ≠ 0 := by
  obtain ⟨j,hj⟩ := odd_charge_count β l α hn n even e law
  rw [magnetic_coeff_one l α hn n even e z,
    ← line_coordinate_iff (angle l α) (magnetic_cap N l α hn) (0,0)]
  change chargedCount N l α = 1 ↔ chargedCount N l α ≤ 1
  omega

theorem odd_smooth_client {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (l : Label) (α : Axis → ℝ) (J : ∀ N : Side, lineSpace N →ₗ[ℂ] H)
    (inj : ∀ N, Function.Injective (J N)) (K : Submodule ℂ H) [FiniteDimensional ℂ K]
    (size : Module.finrank ℂ K ≤ 2) (comp : ZeroCompact l α (0,0) J K) :
    ∃ n₀ : ℕ, ∀ N : Side, n₀ ≤ N.val → ∀ n : ℕ, N.val = 2*n →
      ∀ (β : ℝ) (b : Faces N), Labelled b l → ∀ e : Order N, OddTraceLaw β l e →
        kernelDim (magnetic N l α) 0 = 2 ∧ partition β b e 0 = 0 ∧
        ((partitionPoly β b e).coeff 1).im = 0 ∧ 0 < ((partitionPoly β b e).coeff 1).re := by
  obtain ⟨m,hu⟩ := charged_upper l α (0,0) J inj K comp
  refine ⟨max m 20,?_⟩
  intro N hn n even β b h e law
  have hn' : 20 ≤ N.val := (le_max_right _ _).trans hn
  have ev : Even N.val := ⟨n,by omega⟩
  have upper : chargedCount N l α ≤ 2 :=
    (hu N ((le_max_left _ _).trans hn) ev).trans size
  refine ⟨?_,(odd_minimal_anchor β b l h α hn' n even e law upper).2⟩
  obtain ⟨j,hj⟩ := odd_charge_count β l α hn' n even e law
  rw [magnetic_count N l α hn']
  omega

theorem no_first_coefficient (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (law : OddTraceLaw β l e) :
    ((partitionPoly β b e).coeff 1).re = 0 ↔
      ∀ U ∈ tsupport (gaugeDensity β b), 6 ≤ kernelDim U 0 := by
  have iff' := leading_iff β b h.1 n even e 1 (odd_floor β b l h n even e law)
  constructor
  · intro eq U hu
    obtain ⟨j,hj⟩ := odd_parity β b l h n even e law U hu
    have ne : kernelDim U 0 ≠ 2*1 := fun bad => (iff'.mpr ⟨U,hu,bad⟩).ne' eq
    omega
  intro six
  refine le_antisymm (le_of_not_gt ?_) (partition_coeff_nonnegative β b h.1 n even e 1).2
  intro pos
  obtain ⟨U,hu,dim⟩ := iff'.mp pos
  have := six U hu
  omega

#print axioms above_floor
#print axioms odd_charge_count
#print axioms odd_minimal_anchor
#print axioms finite_charge_test
#print axioms odd_smooth_client
#print axioms no_first_coefficient
end Actual1655.EvenFlux
