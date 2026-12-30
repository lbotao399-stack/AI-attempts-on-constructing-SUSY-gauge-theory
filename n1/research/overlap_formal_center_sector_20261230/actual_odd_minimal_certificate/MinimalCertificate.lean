import SparseMagnetic

/-! Distinguish the strict linear coefficient from the assertion that
it is the leading term. The latter is equivalent here to the separately
unproved support-wide floor once a witness is present. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

theorem linear_iff_two (β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) :
    0 < ((partitionPoly β b e).coeff 1).re ↔
      ∃ U ∈ tsupport (gaugeDensity β b), kernelDim U 0 = 2 := by
  constructor
  · intro pos
    by_contra none
    have zero : (partitionPoly β b e).coeff 1 = 0 := by
      apply zero_on_support β b sym n even e 1
      intro U hu
      have c := support_cap β b sym U hu
      have ne : kernelDim U 0 ≠ 2 := fun eq => none ⟨U,hu,eq⟩
      have dimU := nullity U c n even
      by_cases high : 1 < zeroPairs U
      · exact coeff_below e U c n even 1 high
      exact coeff_parity e U c n even 1 (by omega)
    simp [zero] at pos
  · rintro ⟨U,hu,dimU⟩
    rw [partition_coeff β b sym n even]
    apply supported_positive β b _ (coeff_cont β b sym n even e 1)
      (fun V hv => (coeff_nonnegative e V (support_cap β b sym V hv) n even 1).2) U hu
    have pos := coeff_leading e U (support_cap β b sym U hu) n even
    rw [show zeroPairs U = 1 by unfold zeroPairs; omega] at pos
    exact pos

theorem constant_zero_iff_floor (β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) :
    partition β b e 0 = 0 ↔ ∀ U ∈ tsupport (gaugeDensity β b), 2 ≤ kernelDim U 0 := by
  constructor
  · intro eq U hu
    have neq : kernelDim U 0 ≠ 0 := by
      intro h
      have p := (massless_iff β b sym n even e).mpr ⟨U,hu,h⟩
      simp [eq] at p
    have dimU := nullity U (support_cap β b sym U hu) n even
    omega
  · intro floor
    rw [← partition_eval β b sym n even,← Polynomial.coeff_zero_eq_eval_zero]
    exact partition_below β b sym n even e 1 floor 0 zero_lt_one

theorem matching_vacuum (β : ℝ) (b : Faces N) (m : Matching) (h : Labelled b (pairedLabel m))
    (hn : N.val = 20) (e : Order N) (u v : LineSite N → ℂ)
    (s : ScalarTest (oriented N m 0) u) (trial : TrialTest (oriented N m 0) v) :
    (∃ z, changeFaces b z = sheets (form (pairedLabel m)) ∧
      0 < gaugeDensity β b (recentered N (pairedLabel m) 0 z) ∧
      kernelDim (recentered N (pairedLabel m) 0 z) 0 = 2 ∧
      coeffAt e 0 (recentered N (pairedLabel m) 0 z) = 0 ∧
      0 < (coeffAt e 1 (recentered N (pairedLabel m) 0 z)).re) ∧
    ((partitionPoly β b e).coeff 1).im = 0 ∧
    0 < ((partitionPoly β b e).coeff 1).re ∧
    (partition β b e 0 = 0 ↔ ∀ U ∈ tsupport (gaugeDensity β b), 2 ≤ kernelDim U 0) := by
  let l := pairedLabel m
  have one : chargedCount N l 0 = 1 := canonical_one m hn u v s trial
  obtain ⟨z,hz⟩ := to_sheet b l h
  have two : kernelDim (recentered N l 0 z) 0 = 2 := by
    rw [transported_count N l 0 hn.ge,one,mul_one]
  have even : N.val = 2*10 := hn
  refine ⟨⟨z,hz,witness_density_pos β _ _ (recentered_witness b l 0 z hz hn.ge),two,
    (magnetic_mass_order l 0 hn.ge 10 even e z).1 0 (by rw [one]; decide),
    (magnetic_coeff_one l 0 hn.ge 10 even e z).mpr one⟩,
    (partition_coeff_nonnegative β b h.1 10 even e 1).1,?_,
    constant_zero_iff_floor β b h.1 10 even e⟩
  exact (linear_iff_two β b h.1 10 even e).mpr
    ⟨_,(recentered_support β b l z hz 0).mpr (magnetic_supported β N l 0 hn.ge),two⟩

#print axioms linear_iff_two
#print axioms constant_zero_iff_floor
#print axioms matching_vacuum
end Actual1655.EvenFlux
